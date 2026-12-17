//! A frozen head (engine piece E2a): the heads one item makes, as an immutable record with its
//! own type tables, items named by key, made by a pure function of the item ([`freeze`]) and
//! read in place by any worker ([`FrozenHead::read`]) or into a body's own type table
//! ([`import`]).
//!
//! ## What a head is, and what of it is shared
//!
//! A head is what a body reads of another item without reading its body (heads.rs): a fn's
//! signature (`FnHead`: inputs, output, generics, bounds, `Self`), an ADT's row (`AdtRow`: its
//! variants' fields, repr, defaults), a constructor's signature (`CtorSig`), a trait's head and
//! members (`TraitHead`, `TraitExtra`), an impl's header (`ImplHead`), an alias, a trait alias,
//! an `impl Trait` return's bounds. Each is filed in the job's `Store`, every type in it a `PTy`:
//! an index into the store's ONE `PortableTys`, whose numbering is the order the job interned
//! terms in. That index is the only part of a head that depends on what the job made before;
//! keys are content-derived (keys.rs), names are hashes of their text (`Name::of`).
//!
//! ## The form
//!
//! Each head is head_record.rs's record (`BZHD`): its terms in a table of its own, numbered by
//! the head's own walk (first use), keys and names as written. This container lists the heads
//! one item's want makes ([`want_heads`]: the item's own first, then the heads made with it,
//! each group by key), so its bytes are those of the item alone, whatever a store made before:
//!
//! ```text
//! "BZFZ" | version u32 | want (tag u8, library key [32], member key [16])
//!        | count u32
//!        | count x (head: tag u8, key [32] | reader digest [32] | offset u32 | len u32)
//!        | the records, in order, back to back
//! ```
//!
//! The reader digest is head_record.rs `reader_digest` (what the head MEANS, its fn text slot
//! zeroed); [`FrozenHead::meaning`] combines them by the formula a `Signature`'s out uses
//! (head_digest.rs `digest_of_heads`), so a frozen head's meaning IS its cell's digest.
//!
//! ## The cell
//!
//! One frozen head per item: the want that makes the item's whole record ([`cell_of`]: an
//! ADT's definition, a trait's members, an impl's header, a fn's signature, an alias's head, an
//! impl fn's own signature). A read of a part of it (a trait's head alone, an ADT's generics)
//! is a read of the whole cell: coarser than the parts, never wrong.
//!
//! The store's side tables a later head or a body reads are in each record (head_record.rs form
//! 9): an ADT's fieldless-enum count, a trait's associated types' parameter counts, outlives
//! clauses and const parameters, an impl's members' frame (whose const parameters are the
//! impl's). A head's regions are in the form (head_record.rs form 22, D148), with their own
//! digest in each entry beside the reader digest. The other lifetime parts are in it too
//! (head_record.rs form 10: `AdtLife`, `ContainerLife`, each made or refused by name, made at [`export`] by lifetimes.rs
//! `Store::make_lives`): the borrow check's `BorrowHead`/`BorrowAdt` facts read the head cell
//! (tables/task.rs `fact_read`), so an edit of a lifetime bound alone moves that cell's meaning
//! and the `Signature` out with it (head_tests.rs `a_lifetime_bound_alone_moves_the_head`).
//!
//! ## A cell that does not freeze (lane HF1)
//!
//! A [`SeededHeads`] keeps each failed cell's OWN failure ([`SeededHeads::failure`]): a cell that
//! failed by itself keeps its typed reason; a cell that needed one that did not freeze keeps that
//! DIRECT need, the first of its own demand order not frozen; each keeps the heads its last
//! attempt read, and its names reads are its own (its owner entered for every attempt). Every ask
//! of a failed cell, the first too, is answered [`FreezeFailure::Again`] naming that cell or its
//! need. So a failure's answer, reason and reads are a function of the cell, whatever order a job
//! or two workers ask in (rule 25; failed_once_tests.rs, with the old rule as its control).

use blaze_drive::cells::Cell;
use blaze_drive::key::{self, ABSENT, Key, Kind, Name, Tool};
use blaze_engine::CellId;
use blaze_id::ItemKey as LibKey;
use blaze_ids::ContentId;
use crate::guarded::{OwnedVec, SharedVec};
use blaze_own::{Alloc, SharedAlloc, Soa, cap::Vec as CapVec};
use blaze_hash::cap::{Map as CapMap, Set as CapSet};
use crate::guarded::Covariant;
use blaze_surface::{ItemKind, RecordBytes};
use blaze_typeck::{ItemKey, PortableTys};

use blaze_scope::body_macros::Prepares;

use crate::front2::by_origin;
use crate::front2::check::{BuildOrder, Records, eval_len};
use crate::front2::consts::{ConstFail, Consts};
use crate::front2::fill::FillError;
use crate::front2::index::Index;
use crate::front2::receiver::Pointers;
use crate::front2::head_record::{self, Head, HeadAt, HeadRecordError, HeadRef};
use crate::front2::heads::{HeadError, HeadFrame, SeedFailed, Seeded, Store, Want};
use crate::front2::keys::{Keys, MemberKind, checker_of, member_key_of, member_kind};
use crate::front2::project::head_digest::{digest_of_heads, want_heads};
use crate::front2::keys::Origin;
use crate::front2::project::head_digest::opaque_origin;

const MAX_POOLED_STORES: usize = 16;
use crate::front2::source::{MemberWant, NamesSource};
use crate::front2::tables::owned_reads::ReadOwners;

const MAGIC: [u8; 4] = *b"BZFZ";
/// Raised on any change of the form; head_record.rs's own version is inside each record.
/// 2: the records are head_record.rs form 9 (the store's side tables).
/// 3: the records are form 10 (every lifetime part, made or refused).
/// 4: an enum's cell holds its tuple variants' ctor heads (head_digest.rs `want_heads`).
/// 5: the records are form 12 (a refused type alias is a record, `K_ALIAS_REFUSED`).
/// 6: the records are form 13 (a member refused alone is a record, `K_FN_REFUSED`), and a
/// trait's members cell holds them (head_digest.rs `want_heads`).
/// 7: the records are form 18 (opaque type terms name their defining heads).
/// 8: the records are form 19 (coherence marks, lifetime arity and field region positions).
/// 9: the records are form 20 (trait heads identify lifetime parameters for call selection).
/// 10: the records are form 22 (a head's regions section, D148), and each entry holds the
/// head's regions digest after its reader digest (head_record.rs `regions_digest`).
/// 11: each entry ends with its head's [`RecordedRegions`] byte: a head of a kind that holds
/// regions is recorded laid or refused by name (D148), never with neither, and every store
/// that files it files the same answer (before, a soft refusal, or regions its cell's freeze
/// never made, reached another store as no entry at all: `UnreadWhy::NoHead`).
/// 12: the [`RecordedRegions`] byte is followed by the refusal's detail
/// ([`head_record::Unlaid::detail`]: a `NotLaid` refusal's typed cause and the signature part
/// it was met in), so a reader in another store is told the class the making store was; the
/// detail moves the refused regions digest too.
pub const VERSION: u32 = 12;
/// How many bytes [`want_bytes`] writes: a cell's name in the form's header, and in a head
/// task's payload (blaze-cli engine_heads.rs `heads_of`).
pub const WANT_BYTES: usize = 1 + 32 + 16;
const AT_BYTES: usize = 1 + 32;
const HEADER: usize = 4 + 4 + WANT_BYTES + 4;
/// A directory entry: the head's place, its reader digest, its regions digest, its record's
/// offset and length, its [`RecordedRegions`] bytes.
const ENTRY: usize = AT_BYTES + 32 + 32 + 4 + 4 + RECORDED;
/// A [`RecordedRegions`]'s bytes: its kind byte, then a refusal's detail.
const RECORDED: usize = 1 + head_record::Unlaid::DETAIL;

/// What a frozen head's entry says of its regions (form 11, D148): its kind holds none, they
/// are laid (its record holds the section), or they are refused by kind. One byte; never
/// "absent" for a kind that holds them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RecordedRegions {
    None,
    Laid,
    Refused(head_record::Unlaid),
}

impl RecordedRegions {
    /// What head `at` of `store`, borrowed as `head`, is recorded with: laid when its regions
    /// are filed; refused by the store's kind when it refused them softly; refused as
    /// [`head_record::Unlaid::NotMade`] when the freeze made the head and never its regions.
    pub fn of(store: &Store<'_>, at: HeadAt, head: HeadRef<'_, '_>) -> RecordedRegions {
        if !head.holds_regions() {
            return RecordedRegions::None;
        }
        if head.regions().is_some() {
            return RecordedRegions::Laid;
        }
        RecordedRegions::Refused(store.regions.unlaid_of(head_record::regions_key(at)).unwrap_or(head_record::Unlaid::NotMade))
    }

    /// Its bytes in an entry (form 12): the kind byte, then a refusal's detail (zeros else).
    fn bytes(self) -> [u8; RECORDED] {
        let mut b = [0u8; RECORDED];
        let [kind, detail @ ..] = &mut b;
        *kind = match self {
            RecordedRegions::None => 0,
            RecordedRegions::Laid => 1,
            RecordedRegions::Refused(u) => {
                *detail = u.detail();
                2 + u.byte()
            }
        };
        b
    }

    /// What bytes `b` record, or `None` for bytes no answer writes (canonical: no detail
    /// beside `None` or `Laid`).
    fn of_bytes(b: [u8; RECORDED]) -> Option<RecordedRegions> {
        let [kind, detail @ ..] = b;
        match kind {
            0 | 1 if detail != [0; head_record::Unlaid::DETAIL] => None,
            0 => Some(RecordedRegions::None),
            1 => Some(RecordedRegions::Laid),
            k => head_record::Unlaid::of_bytes(k - 2, detail).map(RecordedRegions::Refused),
        }
    }
}

#[cfg(test)]
#[path = "adt_facts_tests.rs"]
mod adt_facts_tests;

#[cfg(test)]
#[path = "fn_qualifier_tests.rs"]
mod fn_qualifier_tests;

/// Why a frozen head was not made.
pub enum FreezeError {
    /// A dependency to drive first. Keep this normal suspension allocation-free.
    Unfrozen { need: Want },
    Failed(Box<FreezeFailure>),
}

const _: () = assert!(core::mem::size_of::<FreezeError>() <= 64);

impl FreezeError {
    fn rows(want: Want, error: crate::front2::rows::RowsError) -> Self {
        Self::failed(FreezeFailure::Head { want, error: HeadError::rows(want, error) })
    }

    #[cold]
    #[inline(never)]
    pub fn failed(mut reason: FreezeFailure) -> Self {
        // Consumers of frozen failures describe every HeadError::Key as two
        // conflicting origins. Keep row capacity and reentrancy distinct there.
        if let FreezeFailure::Head { want, error } = &mut reason {
            if let HeadError::Key(clash) = error {
                if let crate::front2::keys::KeyFailure::Rows(rows) = &clash.cause {
                    *error = HeadError::item(want.key(), crate::front2::types::Why::from(*rows));
                }
            }
        }
        Self::Failed(Box::new(reason))
    }

    pub fn failure(&self) -> Option<&FreezeFailure> {
        match self {
            Self::Unfrozen { .. } => None,
            Self::Failed(reason) => Some(reason),
        }
    }
}

impl core::fmt::Debug for FreezeError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Failed(reason) => core::fmt::Debug::fmt(reason, f),
            Self::Unfrozen { need } => f.debug_struct("Unfrozen").field("need", need).finish(),
        }
    }
}

impl core::fmt::Display for FreezeError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Failed(reason) => write!(f, "{reason}"),
            Self::Unfrozen { need } => write!(f, "frozen head: cell {:?} was asked inside another cell's freeze before it was frozen (front2 tables/head.rs `SeededHeads`)", need),
        }
    }
}

/// A terminal refusal, kept off the successful and suspended return paths.
#[derive(Debug)]
pub enum FreezeFailure {
    /// The owner could not be opened. This is a request failure, never a failed cell.
    OwnerScope { want: Want, why: &'static str },
    /// `want` is no item's whole want: its cell is `cell` ([`cell_of`]).
    NotACell { want: Want, cell: Want },
    /// What item `want` names could not be told (the names library's row).
    Fill { want: Want, error: FillError },
    /// No want makes checker key `key` (an anonymous constant's, or no item's).
    NoWant { key: ItemKey, error: FillError },
    /// The head could not be made. A `HeadError::Item` with `Why::NeedConst` is a head whose
    /// type holds a constant only the const evaluator answers (an array length), met by
    /// [`freeze`], which has no evaluator ([`freeze_seeded`] asks its source's: [`Const`]).
    ///
    /// [`Const`]: FreezeFailure::Const
    Head { want: Want, error: HeadError },
    /// The head of `want` needs constant `c`'s value (`Why::NeedConst`), which its source's
    /// evaluator did not give ([`ConstSource::eval_const`]).
    Const { want: Want, c: LibKey, error: ConstRefused },
    /// Head `at` of `want` was not written as a record.
    Record { want: Want, at: HeadAt, error: HeadRecordError },
    /// A field past what the form holds.
    TooBig { want: Want, what: &'static str },
    /// The bytes a source handed back do not read as a frozen head.
    Read { want: Want, error: FrozenError },
    /// The names library has no text of cell `want`'s item: the head task has no key from text.
    NoText { want: Want },
    /// One ask needed a chain of cells, each needing the next, deeper than [`MOST_MAKING`]:
    /// its outermost cell and its innermost four.
    TooDeep { depth: usize, outermost: Want, innermost: [Want; 4] },
    /// One ask took more than `most` freeze attempts ([`SeededHeads`]'s driver).
    Steps { want: Want, most: usize },
    /// Cell `want` did not freeze, and every ask of it, the first too, is answered this (lane HF1:
    /// the answer is a function of the cell, never of who asked first). `failed == want`: its own
    /// freeze failed, its typed reason kept by its source ([`SeededHeads::failure`],
    /// [`CellFailure::Own`]). Else it needed cell `failed`, its DIRECT need (the first that did not
    /// freeze in its own demand order), which did not freeze ([`CellFailure::Needs`]).
    Again { want: Want, failed: Want },
    /// Cell `want` is not the asker's to freeze, and its knower holds no bytes of it
    /// ([`Known::Refused`]): a member crate's head a body asked that its head task did not
    /// freeze for the body's unit.
    NotTheirs { want: Want, why: NotTheirs },
}

impl core::fmt::Display for FreezeFailure {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            FreezeFailure::OwnerScope { want, why } => write!(f, "opening the owner of head {want:?}: {why}"),
            FreezeFailure::NotACell { want, cell } => write!(f, "frozen head: {want:?} is no item's whole want; its item's is {cell:?}"),
            FreezeFailure::Fill { want, error } => write!(f, "frozen head of {want:?}: {error:?}"),
            FreezeFailure::NoWant { key, error } => write!(f, "head cell of key {key:?}: no want makes it: {error:?}"),
            FreezeFailure::Head { want, error } => write!(f, "frozen head of {want:?}: {error}"),
            FreezeFailure::Const { want, c, error } => write!(f, "frozen head of {want:?}: the value of constant {c:?}: {error}"),
            FreezeFailure::Record { want, at, error } => write!(f, "frozen head of {want:?}, head {at:?}: {error}"),
            FreezeFailure::TooBig { want, what } => write!(f, "frozen head of {want:?}: {what} past what the form holds"),
            FreezeFailure::Read { want, error } => write!(f, "frozen head of {want:?}: {error}"),
            FreezeFailure::NoText { want } => write!(f, "head task of {want:?}: the names library has no text of its item"),
            FreezeFailure::TooDeep { depth, outermost, innermost } => {
                write!(f, "frozen head: a chain of {depth} cells, each needing the next, is deeper than {MOST_MAKING}: from {outermost:?} to {innermost:?}")
            }
            FreezeFailure::Steps { want, most } => write!(f, "frozen head of {want:?}: more than {most} freeze attempts"),
            FreezeFailure::Again { want, failed } if want == failed => write!(f, "frozen head of {want:?}: its freeze failed (its own reason is kept by its source: front2 tables/head.rs `SeededHeads::failure`)"),
            FreezeFailure::Again { want, failed } => write!(f, "frozen head of {want:?}: not made, as cell {failed:?} it needs did not freeze"),
            FreezeFailure::NotTheirs { why, .. } => write!(f, "{}", why.said()),
        }
    }
}

/// Why a freeze did not get a constant's value ([`ConstSource::eval_const`]).
#[derive(Debug)]
pub enum ConstRefused {
    /// The source has no constant evaluator ([`SeededHeadsOpts::consts`] `None`).
    NoEvaluator,
    /// The evaluator refused it (check.rs `eval_len`).
    Eval(ConstFail),
    /// It was evaluated, and the head asked for it again: its value was not filed.
    NotFiled,
    /// The head asked for more than [`MOST_FREEZE_CONSTS`] constants.
    TooMany { most: usize },
    /// The constant's own head (its type) needs constant `of`'s value first.
    TypeNeedsConst { of: LibKey },
}

impl core::fmt::Display for ConstRefused {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            ConstRefused::NoEvaluator => write!(f, "the freeze has no constant evaluator"),
            ConstRefused::Eval(e) => write!(f, "{e}"),
            ConstRefused::NotFiled => write!(f, "evaluated, and asked for again: its value was not filed"),
            ConstRefused::TooMany { most } => write!(f, "the head asks for more than {most} constants"),
            ConstRefused::TypeNeedsConst { of } => write!(f, "its own type needs the value of constant {of:?} first"),
        }
    }
}

/// How many constants one freeze evaluates at most (rule 18).
pub const MOST_FREEZE_CONSTS: usize = 1024;

/// What evaluates a constant a frozen head's type holds (an array length naming a constant,
/// an anonymous constant `[u8; 1 << 2]`): the body side's evaluator behind one seam.
pub trait ConstValues<'n> {
    /// Evaluates constant `c` (a `Why::NeedConst`'s key: a constant item's, or the need key of
    /// an anonymous constant asked in `store`) and files its bits in `store.maps.const_bits`,
    /// as check.rs `eval_len` does in a body's store.
    fn eval(&mut self, store: &mut Store<'n>, keys: &mut Keys, c: LibKey) -> Result<(), ConstFail>;
}

/// The store path's own evaluator (check.rs `eval_len` over a `Records` of the freeze's store),
/// with checked bodies and values retained only inside one freeze. Neither
/// type IDs nor the owner's accumulated reads can cross a store reset.
pub struct StoreConsts<'r, 'n, S> {
    pub names: S,
    pub index: &'r Index<'n>,
    pub prepared: &'r Prepares<'n>,
}

impl<'n, S: NamesSource<'n>> StoreConsts<'_, 'n, S> {
    /// Evaluates constant `c` using caller-owned reusable `bucket_scratch` (reset before and
    /// after evaluation via [`FreezeScratch::with_batch_alloc`]), avoiding repeated 512 MiB
    /// `mmap`/`munmap` churn across constant evaluations on one worker.
    pub fn eval_in_scratch(
        &mut self,
        store: &mut Store<'n>,
        keys: &mut Keys,
        c: LibKey,
        bucket_scratch: &mut FreezeScratch,
    ) -> Result<(), ConstFail> {
        if self.fold_item(store, keys, c)? {
            return Ok(());
        }
        self.eval_full(store, keys, c, bucket_scratch)
    }

    fn eval_full(
        &self, store: &mut Store<'n>, keys: &mut Keys, c: LibKey, bucket_scratch: &mut FreezeScratch,
    ) -> Result<(), ConstFail> {
        let alloc = store.tys.alloc();
        let mut saved = store.freeze_consts.take();
        let mut fresh;
        let consts = match saved.as_deref_mut() {
            Some(saved) => saved,
            None => {
                fresh = Consts::new_in(alloc);
                &mut fresh
            }
        };
        let result = bucket_scratch.with_batch_alloc(|bucket_alloc, _| {
            let mut buckets = Some(crate::front2::buckets::Buckets::for_source_in(self.names, self.index, bucket_alloc));
            let mut r = Records { names: self.names, keys, index: self.index, store, buckets: &mut buckets, order: BuildOrder::AsAsked, consts: Some((consts, self.prepared)) };
            eval_len(&mut r, c)
        });
        store.freeze_consts = saved;
        result
    }

    /// Run inside the named-item singleflight so its tee records the body
    /// text even on this path. A frozen signature alone proves no initializer.
    fn fold_item(&self, store: &mut Store<'n>, keys: &mut Keys, c: LibKey) -> Result<bool, ConstFail> {
        let item = checker_of(c);
        if !matches!(keys.origin(item), Some(Origin::Item(lib)) if *lib == c)
            || store.maps.const_proofs.is_some()
            || !store.maps.anon_asked.borrow().is_empty() || !store.maps.qpaths.borrow().is_empty()
            || !store.maps.inherents.borrow().is_empty() || store.locals.head(item).is_some()
            || !matches!(self.names.detail_of(c), Some(blaze_surface::ItemDetail::Const { body_holds_items: false }))
        {
            return Ok(false);
        }
        let Some(row) = self.names.text_of(c) else { return Ok(false) };
        if row.text.len() > 256 { return Ok(false); }
        let text = row.text.trim();
        let Some(decl) = text.strip_prefix("pub ").unwrap_or(text).strip_prefix("const ") else { return Ok(false) };
        let Some((signature, rhs)) = decl.strip_suffix(';').and_then(|d| d.split_once('=')) else { return Ok(false) };
        let Some((name, written)) = signature.split_once(':') else { return Ok(false) };
        // Generic declarations and where clauses need the full checker,
        // even if the result happens to be a literal.
        let name = name.trim();
        if name.is_empty() || !name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_') {
            return Ok(false);
        }
        let Some(&(_, ty)) = crate::front2::types::PRIMS.iter().find(|(name, _)| *name == written.trim()) else { return Ok(false) };
        let Some(bits) = crate::front2::consts::primitive_bits(rhs, ty) else { return Ok(false) };
        if !has_const_context(self.names, c) {
            return Ok(false);
        }
        let marks = crate::front2::item_site::item_marks(self.names, c, row.text).map_err(|lost| ConstFail::Body {
            item, error: crate::front2::body::BodyError::Generics { item: c, why: lost.why() },
        })?;
        if marks.is_some() {
            // lower_at validates the token column against the exact item slice.
            return Ok(false);
        }
        // Resolve the declared type, including shadowing and hygiene, just
        // as lower_fn does. A named miss may have an isolated evaluation store.
        if !store.fns.contains_key(&item) {
            store.ensure(self.names, keys, Want::Fn(c)).map_err(|error| ConstFail::Body {
                item, error: crate::front2::body::BodyError::Head { item: c, error },
            })?;
        }
        let Some(head) = store.fns.get(&item) else { return Ok(false) };
        if !head.has_body || store.tys.view().get(head.output) != Some(&ty) { return Ok(false); }
        store.read_const_body(self.names, keys, item).map_err(|error| ConstFail::Body { item, error })?;
        file_primitive(store, c, ty, bits);
        Ok(true)
    }
}

impl<'n, S: NamesSource<'n>> ConstValues<'n> for StoreConsts<'_, 'n, S> {
    fn eval(&mut self, store: &mut Store<'n>, keys: &mut Keys, c: LibKey) -> Result<(), ConstFail> {
        if self.fold_item(store, keys, c)? {
            return Ok(());
        }
        // Back transient `Buckets` in a per-eval `FreezeScratch` so repeated `StoreConsts::eval`
        // calls inside a single head task release their `ImplRow` tables immediately instead of
        // accumulating in the outer bump-only `FreezeScratch` (`heads_of`).
        let mut bucket_scratch = FreezeScratch::new(512 << 20, 0, blaze_mem::Tag::Infer)
            .map_err(|_| ConstFail::Eval("could not reserve constant-evaluation buckets scratch frame".into()))?;
        self.eval_full(store, keys, c, &mut bucket_scratch)
    }
}

/// The engine's id of constant `c`'s VALUE, read by a frozen head whose type holds it: a part
/// of `c`'s own `Signature` other than the whole head (part 0, [`cell_id`]), so an edit that
/// moves the value moves the read and one that keeps it (a comment) does not. Its digest is
/// [`const_value_digest`] of the bits.
pub fn const_value_cell(c: LibKey) -> CellId {
    CellId { of: signature_name(checker_of(c).0.to_be_bytes()), cell: Cell(CONST_VALUE_PART) }
}

/// The part of a constant's `Signature` its value is ([`const_value_cell`]).
const CONST_VALUE_PART: [u8; 16] = *b"constant value\0\0";

/// The digest a reader of [`const_value_cell`] records: of the value's bits alone.
pub fn const_value_digest(bits: u128) -> ContentId {
    ContentId::of("blaze frozen head: a constant's value", &bits.to_le_bytes())
}

/// Why bytes do not read as a frozen head.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FrozenError {
    /// The provisional bytes used to close a cycle must match its completed import.
    CycleChanged,
    /// Not `BZFZ`.
    NotThisRecord,
    /// Another version of the form: rebuilt, never migrated.
    Version { found: u32 },
    /// The record under the requested cell belongs to another item.
    WrongCell { found: Want },
    /// The bytes end inside `what`.
    Short { what: &'static str },
    /// A tag that is no value of `what`.
    Byte { what: &'static str, byte: u8 },
    /// Head `entry`'s record does not start where the one before it ended.
    Order { entry: u32 },
    /// Bytes after the last head's record.
    Trailing { at: usize },
}

impl core::fmt::Display for FrozenError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            FrozenError::CycleChanged => write!(f, "frozen head changed when its cycle closed (rule 21)"),
            FrozenError::NotThisRecord => write!(f, "frozen head: not a frozen head (no `BZFZ`)"),
            FrozenError::Version { found } => write!(f, "frozen head: version {found}, this reader is {VERSION}: rebuild it"),
            FrozenError::WrongCell { found } => write!(f, "frozen head: the supplied record belongs to {found:?}"),
            FrozenError::Short { what } => write!(f, "frozen head: the bytes end inside {what}"),
            FrozenError::Byte { what, byte } => write!(f, "frozen head: {byte:#04x} is no value of {what}"),
            FrozenError::Order { entry } => write!(f, "frozen head: head {entry}'s record does not start where the one before it ended"),
            FrozenError::Trailing { at } => write!(f, "frozen head: bytes after the last head's record (at byte {at})"),
        }
    }
}

/// The engine's name of the head cell of the item whose checker key is `item` (big-endian, as
/// a body's fact names it): the `Signature` whose subject is the key padded to 32 bytes. The
/// one home of that form (tables/task.rs `cell_id` calls it).
pub fn signature_name(item: [u8; 16]) -> Name {
    let mut subject = [0u8; 32];
    for (byte, value) in subject.iter_mut().zip(item) {
        *byte = value;
    }
    Name::new(Kind::Signature, ContentId(subject))
}

/// The engine's id of head cell `cell` (a [`cell_of`] want): its item's [`signature_name`]
/// (`f` for an impl fn's own signature, the item's checker key otherwise), one part meaning
/// the whole cell (part 0; splitting a cell into parts waits for a measurement that asks).
pub fn cell_id(cell: Want) -> CellId {
    let item = match cell {
        Want::MemberFn(_, f) => f,
        Want::Head(k) | Want::Adt(k) | Want::Members(k) | Want::Impl(k) | Want::Fn(k) => checker_of(k),
    };
    CellId { of: signature_name(item.0.to_be_bytes()), cell: Cell([0; 16]) }
}

/// The head cell a body's fact about checker key `key` reads: the want that makes `key`
/// (by_origin.rs `key_want`: a constructor's is its ADT's, a trait member's its trait's, an
/// impl constant's its impl's), then its [`cell_of`]. A fact's key is not always its cell's
/// item: the cell's is what the read must name.
pub fn fact_cell<'n, N: NamesSource<'n>>(names: N, keys: &Keys, key: ItemKey) -> Result<Want, FreezeError> {
    let fill = |error| FreezeError::failed(FreezeFailure::NoWant { key, error });
    let kind = by_origin::kind_of_key(names, keys, key).map_err(fill)?;
    cell_of(names, by_origin::key_want(names, keys, key, kind).map_err(fill)?)
}

/// The cell `want` is read by: the want that makes its item's whole record (by_origin.rs
/// `item_want`). A trait's head is its members' cell, an ADT's generics its definition's; an
/// impl's fn and an item declared in a body keep their own.
pub fn cell_of<'n, N: NamesSource<'n>>(names: N, want: Want) -> Result<Want, FreezeError> {
    match want {
        Want::Head(lib) | Want::Adt(lib) | Want::Members(lib) => {
            let fill = |error| FreezeError::failed(FreezeFailure::Fill { want, error });
            by_origin::item_want(names, by_origin::kind_of_lib(names, lib).map_err(fill)?).map_err(fill)
        }
        Want::Impl(_) | Want::Fn(_) | Want::MemberFn(..) => Ok(want),
    }
}

/// `want`'s bytes in the form's header, and the order cells are sorted by.
pub fn want_bytes(want: Want) -> [u8; WANT_BYTES] {
    let (tag, lib, member) = match want {
        Want::Head(k) => (1, k, None),
        Want::Adt(k) => (2, k, None),
        Want::Impl(k) => (3, k, None),
        Want::Fn(k) => (4, k, None),
        Want::Members(k) => (5, k, None),
        Want::MemberFn(k, f) => (6, k, Some(f)),
    };
    let mut out = [0; WANT_BYTES];
    let [kind, bytes @ ..] = &mut out;
    *kind = tag;
    let member = member.map_or([0; 16], |f| f.0.to_le_bytes());
    for (byte, value) in bytes.iter_mut().zip(lib.0.0.iter().chain(member.iter())) {
        *byte = *value;
    }
    out
}

fn want_of(b: &[u8; WANT_BYTES]) -> Result<Want, FrozenError> {
    let [tag, bytes @ ..] = b;
    let lib = LibKey(ContentId(frozen_field(bytes, 0)?));
    let member = frozen_field(bytes, 32)?;
    Ok(match *tag {
        1 => Want::Head(lib),
        2 => Want::Adt(lib),
        3 => Want::Impl(lib),
        4 => Want::Fn(lib),
        5 => Want::Members(lib),
        6 => Want::MemberFn(lib, ItemKey(u128::from_le_bytes(member))),
        byte => return Err(FrozenError::Byte { what: "the want's kind", byte }),
    })
}

fn at_bytes(at: HeadAt) -> [u8; AT_BYTES] {
    let mut out = [0; AT_BYTES];
    let (tag, key): (u8, KeyOf) = match at {
        HeadAt::Fn(k) => (1, KeyOf::Checker(k)),
        HeadAt::Adt(k) => (2, KeyOf::Lib(k)),
        HeadAt::Ctor(k) => (3, KeyOf::Checker(k)),
        HeadAt::Trait(k) => (4, KeyOf::Lib(k)),
        HeadAt::Impl(k) => (5, KeyOf::Checker(k)),
        HeadAt::Alias(k) => (6, KeyOf::Lib(k)),
        HeadAt::TraitAlias(k) => (7, KeyOf::Lib(k)),
        HeadAt::Opaque(k) => (8, KeyOf::Checker(k)),
    };
    let [kind, bytes @ ..] = &mut out;
    *kind = tag;
    match key {
        KeyOf::Lib(k) => *bytes = k.0.0,
        KeyOf::Checker(k) => {
            for (byte, value) in bytes.iter_mut().zip(k.0.to_le_bytes()) {
                *byte = value;
            }
        }
    }
    out
}

/// A head's key as [`at_bytes`] writes it: a library key whole, a checker key in 16 bytes.
enum KeyOf {
    Lib(LibKey),
    Checker(ItemKey),
}

fn at_of(b: &[u8; AT_BYTES]) -> Result<HeadAt, FrozenError> {
    let [tag, bytes @ ..] = b;
    let lib = LibKey(ContentId(*bytes));
    let ck = ItemKey(u128::from_le_bytes(frozen_field(bytes, 0)?));
    let at = match *tag {
        1 => HeadAt::Fn(ck),
        2 => HeadAt::Adt(lib),
        3 => HeadAt::Ctor(ck),
        4 => HeadAt::Trait(lib),
        5 => HeadAt::Impl(ck),
        6 => HeadAt::Alias(lib),
        7 => HeadAt::TraitAlias(lib),
        8 => HeadAt::Opaque(ck),
        byte => return Err(FrozenError::Byte { what: "a head's kind", byte }),
    };
    if matches!(at, HeadAt::Fn(_) | HeadAt::Ctor(_) | HeadAt::Impl(_) | HeadAt::Opaque(_)) {
        if let Some(&byte) = bytes.iter().skip(16).find(|&&x| x != 0) {
            return Err(FrozenError::Byte { what: "a checker key's padding", byte });
        }
    }
    Ok(at)
}

/// What [`export`] writes beside the form: nothing, or (a test's planted bug only) a job-local
/// id, the store's index of each fn's output, after its record.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Plant {
    None,
    /// The bug the history test must catch: a `PTy` index of the job's own table exported.
    JobLocalId,
}

/// The heads `want` made in `store`, frozen ([`want_heads`]; see the module docs). `want` must
/// be made in `store`. The bytes are a function of the heads alone: two stores that made the
/// same item give equal bytes whatever else each made before.
pub fn export<'n, 'a, N: NamesSource<'n>>(names: N, keys: &Keys, store: &mut Store<'n>, want: Want, plant: Plant, alloc: Alloc<'a>) -> Result<RecordBytes<'a>, FreezeError> {
    let mut enc_scratch = head_record::EncodeScratch::new_in(alloc);
    export_with_scratch(names, keys, store, want, plant, alloc, &mut enc_scratch)
}

fn export_with_scratch<'n, 'a, N: NamesSource<'n>>(
    names: N,
    keys: &Keys,
    store: &mut Store<'n>,
    want: Want,
    plant: Plant,
    alloc: Alloc<'a>,
    enc_scratch: &mut head_record::EncodeScratch<'a>,
) -> Result<RecordBytes<'a>, FreezeError> {
    let heads = want_heads(store, want, alloc);
    // Each head's encoded lifetime part (ADTs, traits, impls; form 22 dropped FnLife), made
    // or refused before it is read.
    store.make_record_lives(names, keys, &heads).map_err(|error| FreezeError::rows(want, error))?;
    let store: &Store<'n> = store;
    let count = u32::try_from(heads.len()).map_err(|_| FreezeError::failed(FreezeFailure::TooBig { want, what: "the head count" }))?;
    // Reserve the directory up front. Append BZHD records to their final buffer,
    // filling each directory entry by offset after the encoder may have grown it.
    let payload = heads.len().checked_mul(ENTRY).and_then(|n| n.checked_add(HEADER))
        .ok_or_else(|| FreezeError::failed(FreezeFailure::TooBig { want, what: "the directory" }))?;
    let mut out = RecordBytes::with_capacity_in(payload, alloc);
    out.extend_from_slice(&MAGIC);
    out.extend_from_slice(&VERSION.to_le_bytes());
    out.extend_from_slice(&want_bytes(want));
    out.extend_from_slice(&count.to_le_bytes());
    out.resize(payload, 0);
    for (i, at) in heads.iter().copied().enumerate() {
        let rec = |error| FreezeError::failed(FreezeFailure::Record { want, at, error });
        let head = head_record::from_store(store, at).map_err(rec)?;
        let origin = |key| crate::front2::project::head_digest::opaque_origin(names, keys, store, key);
        let offset = u32::try_from(out.len() - payload).map_err(|_| FreezeError::failed(FreezeFailure::TooBig { want, what: "the records" }))?;
        // Single-pass encoding: appends the record bytes directly into `out` and computes
        // both the erased reader digest (`meaning`) and the regions digest (`regions`, form 22).
        let (meaning, regions) = head_record::encode_with_digests_into(head, store.tys.view(), &origin, enc_scratch, &mut out).map_err(rec)?;
        // A refusal's kind and detail are part of what a region reader reads
        // (`UnreadWhy::Refused`): they move the regions digest too (forms 11, 12).
        let recorded = RecordedRegions::of(store, at, head);
        let regions = match recorded {
            RecordedRegions::Refused(_) => {
                let mut input = [0u8; 32 + RECORDED];
                for (byte, value) in input.iter_mut().zip(regions.0.iter().chain(recorded.bytes().iter())) {
                    *byte = *value;
                }
                ContentId::of("blaze-ladder frozen head refused regions 2", &input)
            }
            RecordedRegions::None | RecordedRegions::Laid => regions,
        };
        if let (Plant::JobLocalId, HeadRef::Fn { head, .. }) = (plant, head) {
            out.extend_from_slice(&head.output.0.to_le_bytes());
        }
        let len = u32::try_from(out.len() - payload).map_err(|_| FreezeError::failed(FreezeFailure::TooBig { want, what: "the records" }))? - offset;
        let start = HEADER + i * ENTRY;
        let mut at_byte = start;
        for part in [
            at_bytes(at).as_slice(), &meaning.0, &regions.0, &offset.to_le_bytes(),
            &len.to_le_bytes(), &recorded.bytes(),
        ] {
            let end = at_byte + part.len();
            out.get_mut(at_byte..end)
                .ok_or_else(|| FreezeError::failed(FreezeFailure::TooBig { want, what: "the directory" }))?
                .copy_from_slice(part);
            at_byte = end;
        }
    }
    Ok(out)
}

/// One item frozen: its bytes and the cells its making read.
pub struct Frozen<'a> {
    pub bytes: RecordBytes<'a>,
    /// Every other cell the item's heads were made from (each [`cell_of`] a want the making
    /// needed, sorted by [`want_bytes`], the item's own left out): a superset of what they
    /// read, since a need's own needs are in it too. The digest seen for each is its cell's
    /// [`FrozenHead::meaning`] ([`reads_seen`]). What the names library answered (paths walked,
    /// a module's items) is not here: those reads are the names cells' (CELL's `CellSink`).
    pub reads: Covariant<'a, CapVec<Want>>,
    /// The constants' values its store held when made, by key (each a `Why::NeedConst` key):
    /// a superset of the values its heads hold (one the evaluator met on the way is in it
    /// too). Read by value ([`const_value_cell`]): the record holds the value, not the
    /// constant's text, so an edit that keeps the value keeps the record.
    pub consts: Covariant<'a, CapVec<(LibKey, u128)>>,
    /// The wants its store made by lowering (heads.rs `Store::lowered`) outside a constant's
    /// evaluation: over a store seeded from frozen heads ([`freeze_seeded`]), only the item's
    /// own.
    pub lowered: u32,
    /// The wants the CONSTANT EVALUATOR made by lowering in its store ([`ConstSource::eval_const`]):
    /// its `Records` make the heads an evaluation needs by an unseeded `Store::ensure`, so a
    /// constant ITEM an anonymous constant names (`[u8; N]`: the anon const's body reads `N`)
    /// has its head lowered again here though `N`'s own cell froze it (owned_reads_tests.rs
    /// `one_source_lowers_each_head_and_evaluates_each_constant_once`, lane H7: the 31st of 30).
    /// Counted apart, so the freeze's floor is stated exactly; seeding the evaluator's store is
    /// front2 check.rs `Records`' piece (the report's NOT DONE).
    pub eval_lowered: u32,
}

/// The item whose whole want is `want`, frozen: a pure function of the item and the names. It
/// is lowered in a scratch store of its own (`frame` and `scratch` hold that store's lowering
/// and table, dropped here), so nothing another item made is in it; `sized` is the program's
/// `Sized` (front2 index.rs `lang("sized")`), as every store is made with; `pointers` the
/// program's receiver pointer types (front2 receiver.rs `Pointers::find`), so a receiver such as
/// `self: Pin<&mut Self>` is decided, never a gap (lane H9, after FL2's finding: with
/// `Pointers::NOT_LOOKED_UP` every struct receiver was a gap and `Future`'s and `Stream`'s
/// dyn-compatibility verdicts were `Gap`).
pub fn freeze<'n, 'a, N: NamesSource<'n>>(
    names: N,
    sized: Option<LibKey>,
    pointers: Pointers,
    want: Want,
    frame: &'n blaze_mem::Frame,
    scratch: Alloc<'static>,
    alloc: Alloc<'a>,
) -> Result<Frozen<'a>, FreezeError> {
    let cell = cell_of(names, want)?;
    if cell != want {
        return Err(FreezeError::failed(FreezeFailure::NotACell { want, cell }));
    }
    let mut store = Store::new(sized, frame, scratch);
    store.pointers = pointers;
    let mut keys = Keys::new_in(scratch);
    let mut needed = Covariant::new(CapVec::new(), alloc);
    store.ensure_noting(names, &mut keys, want, &mut |w| with alloc = alloc { needed.push(w); }).map_err(|error| FreezeError::failed(FreezeFailure::Head { want, error }))?;
    finish(names, &keys, &mut store, want, &needed, alloc)
}

/// The item whose whole want is `want`, frozen as [`freeze`] freezes it, in a store SEEDED
/// from frozen heads: each head its making needs from another cell is read from `source`'s
/// frozen record of that cell ([`import`] into the store's table, filed by heads.rs
/// `Store::file_heads`), never lowered again; only the item's own wants are lowered (and a
/// cell `source` is making up its stack, [`HeadSource::open`]: two items needing each other's
/// heads). Its bytes equal [`freeze`]'s (head_tests.rs `a_seeded_freeze_lowers_each_item_once`).
///
/// A head whose type holds a constant (`Why::NeedConst`) has it evaluated by `source`
/// ([`ConstSource::eval_const`], filed in the store) and is made again, as check.rs `make`
/// does for a body's store; each constant once, at most [`MOST_FREEZE_CONSTS`].
pub fn freeze_seeded<'n, 'a, N: NamesSource<'n>, H: ConstSource<'n>>(
    names: N,
    sized: Option<LibKey>,
    pointers: Pointers,
    want: Want,
    source: &mut H,
    frame: &'n blaze_mem::Frame,
    scratch: Alloc<'static>,
    alloc: Alloc<'a>,
) -> Result<Frozen<'a>, FreezeError> {
    let mut needed = Covariant::new(CapVec::new(), alloc);
    freeze_noting(names, sized, pointers, want, source, frame, scratch, alloc, &mut needed)
}

/// [`freeze_seeded`], each need its making met noted in `needed` as it is met (before its seed),
/// whether the freeze ends made or failed: what a FAILED cell read of other heads, up to and
/// with the need whose seed failed ([`SeededHeads::failure`]).
fn freeze_noting<'n, 'a, N: NamesSource<'n>, H: ConstSource<'n>>(
    names: N,
    sized: Option<LibKey>,
    pointers: Pointers,
    want: Want,
    source: &mut H,
    frame: &'n blaze_mem::Frame,
    scratch: Alloc<'static>,
    alloc: Alloc<'a>,
    needed: &mut Covariant<'a, CapVec<Want>>,
) -> Result<Frozen<'a>, FreezeError> {
    let cell = cell_of(names, want)?;
    if cell != want {
        return Err(FreezeError::failed(FreezeFailure::NotACell { want, cell }));
    }
    // Boxed, made in a frame of its own: this frame stays on the stack under every head the
    // freeze makes (blaze-int notes t29 overflow-bt4.txt: 62,096 bytes, a debug frame giving
    // the store's value and its temporary a slot each).
    let mut store = store_boxed(sized, pointers, frame, scratch);
    let mut keys = Keys::new_in(scratch);
    let mut asked = Covariant::new(CapSet::new(), alloc);
    let mut last_const = want.key();
    // What the constant evaluator lowered in this store ([`Frozen::eval_lowered`]).
    let mut by_eval = 0u32;
    for _ in 0..=MOST_FREEZE_CONSTS {
        let c = match ensure_in(names, want, want, source, &mut *store, &mut keys, needed, scratch) {
            Ok(()) => {
                let mut frozen = finish(names, &keys, &mut *store, want, needed.as_slice(), alloc)?;
                frozen.lowered = frozen.lowered.saturating_sub(by_eval);
                frozen.eval_lowered = by_eval;
                return Ok(frozen);
            }
            Err(Need::Fail(e)) => return Err(e),
            Err(Need::Const(c)) => c,
        };
        let fresh = with alloc = alloc { asked.insert(c) };
        if !fresh {
            return Err(FreezeError::failed(FreezeFailure::Const { want, c, error: ConstRefused::NotFiled }));
        }
        if asked.len() > MOST_FREEZE_CONSTS {
            break;
        }
        last_const = c;
        // A constant ITEM's value is evaluated from its head (its type) and its body: its head
        // is made first, a need of this cell like any other (seeded from its frozen record),
        // so its type is in the read list beside its value. An anonymous constant (no text in
        // the names library) is filed by the evaluator from the ask in this store.
        if names.seeded_text_of(c).is_some() && !store.made(Want::Fn(c)) {
            // Its key's origin, which the evaluator lowers its body by (keys.rs `library_in`;
            // `Front2::new` files every item's in a body's keys, a freeze's start empty).
            keys.item(c).map_err(|clash| FreezeError::failed(FreezeFailure::Head { want, error: HeadError::key(clash) }))?;
            match ensure_in(names, want, Want::Fn(c), source, &mut *store, &mut keys, needed, scratch) {
                Ok(()) => {}
                Err(Need::Fail(e)) => return Err(e),
                Err(Need::Const(of)) => return Err(FreezeError::failed(FreezeFailure::Const { want, c, error: ConstRefused::TypeNeedsConst { of } })),
            }
        }
        eval_const_into(names, want, c, source, &mut *store, &mut keys, &mut by_eval, scratch)?;
    }
    let c = last_const;
    Err(FreezeError::failed(FreezeFailure::Const { want, c, error: ConstRefused::TooMany { most: MOST_FREEZE_CONSTS } }))
}

/// One in-progress cell freeze parked on [`SeededHeads::making`] across `Unfrozen` pauses:
/// keeps the populated `Store`, `Keys`, `HeadFrame` stack (with lowered `FrameLowering`s), and
/// constant-evaluation progress intact so resuming after a dependency freezes does zero redundant
/// store creation, re-import, or re-lowering.
struct MakingFrame<'n, 'a> {
    used_open_head: bool,
    want: Want,
    store: blaze_own::Box<Store<'n>, Alloc<'static>>,
    keys: Keys,
    stack: Covariant<'static, CapVec<HeadFrame<'n>>>,
    const_stack: Covariant<'static, CapVec<HeadFrame<'n>>>,
    in_const: Option<LibKey>,
    pending_seed: Option<Want>,
    asked: Covariant<'a, CapSet<LibKey>>,
    by_eval: u32,
    noted: Covariant<'a, CapVec<Want>>,
    last_const: LibKey,
}

type ActiveFrame<'n, 'a> = blaze_own::Box<MakingFrame<'n, 'a>, Alloc<'a>>;

// Keep the driver buffers at stable addresses. An attempt may recursively ask the
// same source for a dependency, so it takes ownership while lending them to the step.
struct DriveScratch<'n, 'a> {
    encode: head_record::EncodeScratch<'a>,
    imports: FrozenImportCacheIn<'n, 'a>,
}

type ScratchBox<'n, 'a> = blaze_own::Box<DriveScratch<'n, 'a>, Alloc<'a>>;

const _: () = assert!(core::mem::size_of::<Option<ActiveFrame<'static, 'static>>>() <= 32);
const _: () = assert!(core::mem::size_of::<Option<ScratchBox<'static, 'static>>>() <= 32);

/// Resumable step of [`freeze_noting`] operating on a parked [`MakingFrame`].
fn freeze_frame_step<'n, 'a, N: NamesSource<'n>, H: ConstSource<'n>>(
    names: N,
    frame: &mut MakingFrame<'n, 'a>,
    source: &mut H,
    scratch: Alloc<'static>,
    alloc: Alloc<'a>,
    enc_scratch: &mut head_record::EncodeScratch<'a>,
    import_cache: &FrozenImportCacheIn<'n, 'a>,
    record_owner_members: bool,
) -> Result<Frozen<'a>, FreezeError> {
    let want = frame.want;
    if let Some(pending) = frame.pending_seed.take() {
        // Seed the exact dependency whose `Unfrozen` paused us before stepping the frame again.
        match seed_cached(names, Some(want), pending, source, &*frame.store, &frame.keys, import_cache, record_owner_members, scratch) {
            Ok(Seeded::Filed | Seeded::Lower) => {}
            Err(e) => return Err(e),
        }
    }
    if let Some(c) = frame.in_const {
        match ensure_in_stack(names, want, source, &mut *frame.store, &mut frame.keys, &mut frame.const_stack, &mut frame.noted, &mut frame.pending_seed, import_cache, record_owner_members, scratch) {
            Ok(()) => {
                frame.in_const = None;
                frame.const_stack.clear();
            }
            Err(Need::Fail(e)) => return Err(e),
            Err(Need::Const(of)) => return Err(FreezeError::failed(FreezeFailure::Const { want, c, error: ConstRefused::TypeNeedsConst { of } })),
        }
        eval_const_into(names, want, c, source, &mut *frame.store, &mut frame.keys, &mut frame.by_eval, scratch)?;
    }
    while frame.asked.len() <= MOST_FREEZE_CONSTS {
        if frame.stack.is_empty() {
            with alloc = scratch { frame.stack.push(HeadFrame::new(want)); }
        }
        let c = match ensure_in_stack(names, want, source, &mut *frame.store, &mut frame.keys, &mut frame.stack, &mut frame.noted, &mut frame.pending_seed, import_cache, record_owner_members, scratch) {
            Ok(()) => {
                let mut frozen = finish_with_scratch(names, &frame.keys, &mut *frame.store, want, frame.noted.as_slice(), alloc, enc_scratch)?;
                frozen.lowered = frozen.lowered.saturating_sub(frame.by_eval);
                frozen.eval_lowered = frame.by_eval;
                return Ok(frozen);
            }
            Err(Need::Fail(e)) => return Err(e),
            Err(Need::Const(c)) => c,
        };
        let fresh = with alloc = alloc { frame.asked.insert(c) };
        if !fresh {
            return Err(FreezeError::failed(FreezeFailure::Const { want, c, error: ConstRefused::NotFiled }));
        }
        if frame.asked.len() > MOST_FREEZE_CONSTS {
            break;
        }
        frame.last_const = c;
        if names.seeded_text_of(c).is_some() && !frame.store.made(Want::Fn(c)) {
            frame.keys.item(c).map_err(|clash| FreezeError::failed(FreezeFailure::Head { want, error: HeadError::key(clash) }))?;
            frame.in_const = Some(c);
            frame.const_stack.clear();
            with alloc = scratch { frame.const_stack.push(HeadFrame::new(Want::Fn(c))); }
            match ensure_in_stack(names, want, source, &mut *frame.store, &mut frame.keys, &mut frame.const_stack, &mut frame.noted, &mut frame.pending_seed, import_cache, record_owner_members, scratch) {
                Ok(()) => {
                    frame.in_const = None;
                    frame.const_stack.clear();
                }
                Err(Need::Fail(e)) => return Err(e),
                Err(Need::Const(of)) => return Err(FreezeError::failed(FreezeFailure::Const { want, c, error: ConstRefused::TypeNeedsConst { of } })),
            }
        }
        eval_const_into(names, want, c, source, &mut *frame.store, &mut frame.keys, &mut frame.by_eval, scratch)?;
    }
    let c = frame.last_const;
    Err(FreezeError::failed(FreezeFailure::Const { want, c, error: ConstRefused::TooMany { most: MOST_FREEZE_CONSTS } }))
}

/// Preserve lower_at's edition and cfg reads for each owner, including
/// primitive memo hits. Missing inputs are diagnosed by the normal lowering.
fn has_const_context<'n>(names: impl NamesSource<'n>, item: LibKey) -> bool {
    let Some(krate) = names.crate_of(item) else { return false };
    names.edition_of(krate).is_some() && names.cfg_atoms(krate).is_some()
}

fn eval_const_into<'n, H: ConstSource<'n>>(
    names: impl NamesSource<'n>,
    want: Want,
    c: LibKey,
    source: &mut H,
    store: &mut Store<'n>,
    keys: &mut Keys,
    by_eval: &mut u32,
    scratch: Alloc<'static>,
) -> Result<(), FreezeError> {
    // A batch may also file siblings or report an infrastructure failure.
    // Leave those transactions intact. Only a standalone ask is independent.
    if store.maps.const_proofs.is_none() && store.maps.qpaths.borrow().is_empty() && store.maps.inherents.borrow().is_empty() {
        let primitive = match store.maps.anon_asked.get_mut().as_slice() {
            [ask] if ask.need == c && ask.body.is_none() && ask.self_ty.is_none() => source.primitive(ask)
                .or_else(|| crate::front2::consts::literal_cast(names, ask))
                .filter(|_| has_const_context(names, ask.module))
                .map(|bits| (ask.ty, bits)),
            [] | [_] | [_, _, ..] => None,
        };
        if let Some((ty, bits)) = primitive {
            // Preserve the synthetic item's origin, hygiene checks and key
            // collision diagnostics, just as check::eval_len_inner does.
            match crate::front2::anon::file_asked(store, keys) {
                Ok(_) => file_primitive(store, c, ty, bits),
                Err(error) => {
                    if let Some(source) = error.row_error() {
                        let error = crate::front2::heads::HeadError::rows(want, source);
                        return Err(FreezeError::failed(FreezeFailure::Head { want, error }));
                    }
                    let why = format!("constant {:?}: {error}", checker_of(c));
                    store.maps.anon_failed.insert(c, why.into_boxed_str());
                }
            }
            return Ok(());
        }
    }
    if !matches!(keys.origin(checker_of(c)), Some(Origin::Item(lib)) if *lib == c) {
        let alloc = store.tys.alloc();
        store.freeze_consts.get_or_insert_with(|| Box::new_in(Consts::new_in(alloc), alloc));
    }
    let before = store.lowered;
    let evaluated = source.eval_const(store, keys, c);
    *by_eval = by_eval.saturating_add(store.lowered.saturating_sub(before));
    match evaluated {
        Ok(()) => Ok(()),
        Err(ConstRefused::Eval(e)) if e.infra_head_error().is_some() => {
            if let Some(head_err) = e.infra_head_error() {
                Err(FreezeError::failed(FreezeFailure::Head { want, error: head_err }))
            } else {
                Err(FreezeError::failed(FreezeFailure::Const { want, c, error: ConstRefused::Eval(e) }))
            }
        }
        Err(error) if matches!(want, Want::Members(_)) => {
            let mut s = blaze_own::String::new_in(scratch);
            if core::fmt::Write::write_fmt(&mut s, format_args!("{error}")).is_err() {
                return Err(FreezeError::failed(FreezeFailure::Const { want, c, error }));
            }
            store.maps.anon_failed.insert(c, Box::from(s.as_str()));
            Ok(())
        }
        Err(error) => Err(FreezeError::failed(FreezeFailure::Const { want, c, error })),
    }
}

fn file_primitive(store: &mut Store<'_>, c: LibKey, ty: blaze_typeck::PNode, bits: u128) {
    store.maps.file_bits_with_ty(c, bits, Some(ty));
    if let Ok(len) = u64::try_from(bits) {
        store.maps.const_lens.insert(c, len);
    }
}

/// Resumable [`ensure_in`]: operates on caller-owned `stack` and records `pending_seed` if a
/// seed fails with [`FreezeError::Unfrozen`].
fn ensure_in_stack<'n, 'a, N: NamesSource<'n>, H: HeadSource>(
    names: N,
    own: Want,
    source: &mut H,
    store: &mut Store<'n>,
    keys: &mut Keys,
    stack: &mut CapVec<HeadFrame<'n>>,
    needed: &mut Covariant<'a, CapVec<Want>>,
    pending_seed: &mut Option<Want>,
    import_cache: &FrozenImportCacheIn<'n, 'a>,
    record_owner_members: bool,
    scratch: Alloc<'static>,
) -> Result<(), Need> {
    let mut failed: Option<FreezeError> = None;
    let notes_alloc = needed.get().1;
    let made = store.ensure_seeded_in(names, keys, stack, &mut |w| with alloc = notes_alloc { needed.push(w); }, &mut |store, keys, need| {
        seed_cached(names, Some(own), need, source, store, keys, import_cache, record_owner_members, scratch).map_err(|e| {
            if matches!(e, FreezeError::Unfrozen { .. }) {
                *pending_seed = Some(need);
            }
            failed = Some(e);
            SeedFailed
        })
    });
    match (made, failed) {
        (Ok(()), _) => Ok(()),
        (Err(HeadError::Seed { .. }), Some(e)) => Err(Need::Fail(e)),
        (Err(error), _) => match error.need_const() {
            Some(c) => Err(Need::Const(c)),
            None => Err(Need::Fail(FreezeError::failed(FreezeFailure::Head { want: own, error }))),
        },
    }
}

/// A freeze's store, made in this frame and boxed in `scratch` (its own allocator): the
/// caller's frame holds the box's two words, never the store ([`freeze_noting`]).
#[inline(never)]
pub fn store_boxed<'n>(sized: Option<LibKey>, pointers: Pointers, frame: &'n blaze_mem::Frame, scratch: Alloc<'static>) -> blaze_own::Box<Store<'n>, Alloc<'static>> {
    let mut store = blaze_own::Box::new_in(Store::new(sized, frame, scratch), scratch);
    store.pointers = pointers;
    store
}

const _: () = assert!(core::mem::size_of::<blaze_own::Box<Store<'static>, Alloc<'static>>>() == 2 * core::mem::size_of::<usize>());

/// Why [`ensure_in`] stopped: a constant's value to evaluate, or the freeze's failure.
enum Need {
    Const(LibKey),
    Fail(FreezeError),
}

/// `target` made in `store` (cell `own`'s freeze), each need seeded from `source`.
fn ensure_in<'n, 'a, N: NamesSource<'n>, H: HeadSource>(
    names: N,
    own: Want,
    target: Want,
    source: &mut H,
    store: &mut Store<'n>,
    keys: &mut Keys,
    needed: &mut Covariant<'a, CapVec<Want>>,
    scratch: Alloc<'static>,
) -> Result<(), Need> {
    let mut failed: Option<FreezeError> = None;
    let notes_alloc = needed.get().1;
    let made = store.ensure_seeded(names, keys, target, &mut |w| with alloc = notes_alloc { needed.push(w); }, &mut |store, keys, need| {
        seed(names, Some(own), need, source, store, keys, scratch).map_err(|e| {
            failed = Some(e);
            SeedFailed
        })
    });
    match (made, failed) {
        (Ok(()), _) => Ok(()),
        (Err(HeadError::Seed { .. }), Some(e)) => Err(Need::Fail(e)),
        (Err(error), _) => match error.need_const() {
            Some(c) => Err(Need::Const(c)),
            None => Err(Need::Fail(FreezeError::failed(FreezeFailure::Head { want: own, error }))),
        },
    }
}

/// What [`freeze`] and [`freeze_seeded`] hand back once `want` is made in `store`.
fn finish<'n, 'a, N: NamesSource<'n>>(names: N, keys: &Keys, store: &mut Store<'n>, want: Want, needed: &[Want], alloc: Alloc<'a>) -> Result<Frozen<'a>, FreezeError> {
    let mut enc_scratch = head_record::EncodeScratch::new_in(alloc);
    finish_with_scratch(names, keys, store, want, needed, alloc, &mut enc_scratch)
}

fn finish_with_scratch<'n, 'a, N: NamesSource<'n>>(
    names: N,
    keys: &Keys,
    store: &mut Store<'n>,
    want: Want,
    needed: &[Want],
    alloc: Alloc<'a>,
    enc_scratch: &mut head_record::EncodeScratch<'a>,
) -> Result<Frozen<'a>, FreezeError> {
    let bytes = export_with_scratch(names, keys, store, want, Plant::None, alloc, enc_scratch)?;
    let mut reads = Covariant::new(CapVec::new(), alloc);
    for w in needed.iter().copied() {
        let c = cell_of(names, w)?;
        if c != want {
            with alloc = alloc { reads.push(c); }
        }
    }
    reads.sort_unstable_by_key(|w| want_bytes(*w));
    crate::guarded::dedup_sorted(&mut reads);
    let mut consts = with alloc = alloc {
        let mut consts = Covariant::new(CapVec::with_capacity(store.maps.const_bits.len()), alloc);
        consts.extend_from_iter(store.maps.const_bits.iter().map(|(k, b)| (*k, *b)));
        consts
    };
    consts.sort_unstable_by_key(|(k, _)| *k);
    Ok(Frozen { bytes, reads, consts, lowered: store.lowered, eval_lowered: 0 })
}

/// The seed of a store making cell `own` (`None`: a body's store, which makes no cell): need
/// `need`'s cell filed from `source`'s frozen record. A freezer lowering its own cell can
/// also lower a need that re-enters the freeze stack. A body requires the completed record.
/// The seed a body's store passes to heads.rs `Store::ensure_seeded`,
/// as [`freeze_seeded`] does (stash the error, hand back `SeedFailed`).
pub fn seed<'n, N: NamesSource<'n>, H: HeadSource>(names: N, own: Option<Want>, need: Want, source: &mut H, store: &Store<'n>, keys: &Keys, scratch: Alloc<'static>) -> Result<Seeded, FreezeError> {
    let cell = cell_of(names, need)?;
    if Some(cell) == own {
        return Ok(Seeded::Lower);
    }
    if source.open(cell) {
        return match own {
            Some(_) => Ok(Seeded::Lower),
            None => Err(FreezeError::Unfrozen { need: cell }),
        };
    }
    file_frozen(names, cell, source.frozen(cell)?, store, keys, scratch)?;
    Ok(Seeded::Filed)
}

fn seed_cached<'n, N: NamesSource<'n>, H: HeadSource>(
    names: N,
    own: Option<Want>,
    need: Want,
    source: &mut H,
    store: &Store<'n>,
    keys: &Keys,
    cache: &FrozenImportCacheIn<'n, '_>,
    record_owner_members: bool,
    scratch: Alloc<'static>,
) -> Result<Seeded, FreezeError> {
    let cell = cell_of(names, need)?;
    if Some(cell) == own {
        return Ok(Seeded::Lower);
    }
    if source.open(cell) {
        return match own {
            Some(_) => Ok(Seeded::Lower),
            None => Err(FreezeError::Unfrozen { need: cell }),
        };
    }
    let owner = record_owner_members.then_some(own).flatten();
    file_frozen_cached_in(names, cell, source.frozen(cell)?, store, keys, cache, owner, scratch)?;
    Ok(Seeded::Filed)
}

fn want_cache_key(cell: Want) -> (u8, LibKey, ItemKey) {
    match cell {
        Want::Head(k) => (0, k, ItemKey(0)),
        Want::Adt(k) => (1, k, ItemKey(0)),
        Want::Members(k) => (2, k, ItemKey(0)),
        Want::Impl(k) => (3, k, ItemKey(0)),
        Want::Fn(k) => (4, k, ItemKey(0)),
        Want::MemberFn(k, f) => (5, k, f),
    }
}

/// A shared fn-text proof can identify up to eight bytes exactly. Longer
/// texts use only a local proof tied to their immutable backing slice.
pub type VerifiedTextKey = (ItemKey, Option<u32>, [u8; 32], usize, u64);

/// Stage-wide bounded cache of verified fn-text proofs shared across [`FrozenImportCache`]
/// instances in different stretches (rule 18 bounded, rule 74 verify once).
pub trait VerifiedTextCache: Sync {
    fn contains(&self, entry: VerifiedTextKey) -> bool;
    fn insert(&self, entry: VerifiedTextKey);
}

#[inline]
fn text_edge_fingerprint(bytes: &[u8]) -> u64 {
    let mut buf = [0u8; 8];
    let n = bytes.len();
    let tail = bytes.iter().skip(n.checked_sub(4).unwrap_or(n));
    for (byte, value) in buf.iter_mut().zip(bytes.iter().take(4).chain(tail)) {
        *byte = *value;
    }
    u64::from_le_bytes(buf)
}

/// The first crate identifies a records scope. A lookup missing in one owner can
/// succeed in another, even when both freezes share the same import cache.
type ImportScope = Option<[u8; 8]>;

/// Allocator-generic core of [`FrozenImportCache`], also embedded inside [`SeededHeads`].
struct FrozenImportCacheIn<'n, 'a> {
    // Kept on `#[may_dangle]` `Map`/`Vec` so `FrozenImportCache<'n>` can be borrowed for `'n`
    // inside `BodyFrame<'n>::heads` (`&'n dyn HeadSeed<'n>`) without dropck requiring `'n` to
    // strictly outlive the cache (`MemberText<'n>` is `Copy`).
    members: core::cell::RefCell<blaze_hash::Map<(ImportScope, (u8, LibKey, ItemKey)), OwnedVec<'a, MemberText<'n>>, blaze_hash::FixedState, Alloc<'a>>>,
    verified: core::cell::RefCell<blaze_hash::Map<VerifiedTextKey, &'n str, blaze_hash::FixedState, Alloc<'a>>>,
    /// Cached `NamesSource::key_beginning` answers across frozen imports in this stretch/batch,
    /// eliminating repeated 3-table binary searches in `file_named_items` while preserving exact
    /// per-owner `NameCell::Beginning` read recording via `owner_beginning_reads` (Rule 21).
    beginnings: core::cell::RefCell<Covariant<'a, CapMap<(ImportScope, [u8; 16]), Option<LibKey>>>>,
    /// Optional stage-wide bounded cache of verified fn-text proofs shared across stretches.
    shared_verified: Option<&'n dyn VerifiedTextCache>,
    /// Tracks which container `LibKey`s have already emitted `NameCell::Members` for the currently
    /// freezing owner in `SeededHeads` (reset whenever the owner changes) so `with_members` hits
    /// record the container's member read at most once per owner (rule 21).
    owner_member_reads: core::cell::RefCell<Option<(Want, Covariant<'a, CapSet<LibKey>>)>>,
    /// Tracks which 16-byte prefixes have already emitted `NameCell::Beginning` for the currently
    /// freezing owner in `SeededHeads` (reset whenever the owner changes) so `key_beginning` hits
    /// record each prefix read at most once per owner (rule 21).
    owner_beginning_reads: core::cell::RefCell<Option<(Want, Covariant<'a, CapSet<[u8; 16]>>)>>,
    alloc: Alloc<'a>,
}

impl<'n, 'a> FrozenImportCacheIn<'n, 'a> {
    fn new_in(alloc: Alloc<'a>) -> Self {
        Self::with_shared_in(alloc, None)
    }

    fn with_shared_in(alloc: Alloc<'a>, shared_verified: Option<&'n dyn VerifiedTextCache>) -> Self {
        Self {
            members: core::cell::RefCell::new(blaze_hash::Map::new(blaze_hash::MapOpts {
                hasher: blaze_hash::FixedState,
                alloc,
                capacity: None,
            })),
            verified: core::cell::RefCell::new(blaze_hash::Map::new(blaze_hash::MapOpts {
                hasher: blaze_hash::FixedState, alloc, capacity: None,
            })),
            beginnings: core::cell::RefCell::new(Covariant::new(CapMap::new(), alloc)),
            shared_verified,
            owner_member_reads: core::cell::RefCell::new(None),
            owner_beginning_reads: core::cell::RefCell::new(None),
            alloc,
        }
    }

    /// A miss records through the names lookup itself. On a hit, replay exactly
    /// the same dependency on the first use by this owner. Without an explicit
    /// owner, only the current sink knows which reads it has already seen.
    fn first_use<K: core::hash::Hash + Eq>(
        &self,
        reads: &core::cell::RefCell<Option<(Want, Covariant<'a, CapSet<K>>)>>,
        owner: Option<Want>,
        key: K,
    ) -> bool {
        let Some(owner) = owner else { return true };
        let mut slot = reads.borrow_mut();
        let (current, seen) = slot.get_or_insert_with(|| (owner, Covariant::new(CapSet::new(), self.alloc)));
        if *current != owner {
            *current = owner;
            seen.clear();
        }
        with alloc = self.alloc { seen.insert(key) }
    }

    fn key_beginning<N: NamesSource<'n>>(&self, names: N, owner: Option<Want>, first: [u8; 16]) -> Option<LibKey> {
        let fresh = self.first_use(&self.owner_beginning_reads, owner, first);
        let key = (names.crate_key(0).map(|k| k.prefix()), first);
        if let Some(&cached) = self.beginnings.borrow().get().0.get(&key) {
            if fresh {
                names.impls_read(super::recorder::TableRead::Names(blaze_scope::names_cells::NameCell::Beginning { first }));
            }
            return cached;
        }
        let found = names.key_beginning(first);
        with alloc = self.alloc { self.beginnings.borrow_mut().insert(key, found); }
        found
    }

    fn with_members<N: NamesSource<'n>, R>(
        &self,
        names: N,
        cell: Want,
        owner: Option<Want>,
        imports: Option<&FrozenImportPlans>,
        f: impl FnOnce(&[MemberText<'n>]) -> R,
    ) -> R {
        if !has_member_list(names, cell) {
            return f(&[]);
        }
        let key = (names.crate_key(0).map(|k| k.prefix()), want_cache_key(cell));
        let fresh = self.first_use(&self.owner_member_reads, owner, cell.key());
        if let Some(list) = self.members.borrow().get(&key) {
            if fresh {
                names.impls_read(super::recorder::TableRead::Names(blaze_scope::names_cells::NameCell::Members { owner: cell.key() }));
            }
            return f(list.as_slice());
        }
        let mut list = container_members(names, cell, self.alloc, imports);
        list.sort_unstable_by_key(|m| (m.key, m.kind != MemberKind::Type));
        let result = f(list.as_slice());
        self.members.borrow_mut().insert(key, list);
        result
    }

    fn verify_text(&self, key: ItemKey, want_len: u32, text_prefix: Option<u32>, want: [u8; 32], text: &'n str) -> bool {
        // The digest proof certifies the text, but each record supplies its own extent.
        if text_prefix.map_or_else(|| u32::try_from(text.len()).ok(), Some) != Some(want_len) {
            return false;
        }
        let entry: VerifiedTextKey = (key, text_prefix, want, text.len(), text_edge_fingerprint(text.as_bytes()));
        // Holding the original borrow rules out address reuse. Equal bytes
        // from a different owner are also a valid proof of the same digest.
        if self.verified.borrow().get(&entry).is_some_and(|&held| core::ptr::eq(held, text) || held == text) {
            return true;
        }
        let shared = self.shared_verified.filter(|_| text.len() <= 8);
        if shared.is_some_and(|cache| cache.contains(entry)) {
            self.verified.borrow_mut().insert(entry, text);
            return true;
        }
        let ok = head_record::verify_fn_text(text, want_len, text_prefix, want);
        if ok {
            self.verified.borrow_mut().insert(entry, text);
            if let Some(shared) = shared {
                shared.insert(entry);
            }
        }
        ok
    }
}

/// Stretch-scoped cache for [`file_frozen_cached`]: remembers each container's sorted member
/// texts and each verified immutable `(fn_key, text_prefix, want_digest, text_len, edge_bytes)`
/// so later bodies in the same stretch (and short texts across stretches via [`VerifiedTextCache`]) skip
/// repeated `each_member_matching` scans and BLAKE3 fn-text re-hashing (rule 74: verify once).
/// Held on the stretch's stack in `alloc` so it leaves zero bytes in the stretch's bump frame
/// and drops cleanly when the stretch ends.
pub struct FrozenImportCache<'n>(FrozenImportCacheIn<'n, 'static>);

impl<'n> FrozenImportCache<'n> {
    pub fn new(alloc: Alloc<'static>) -> Self {
        Self(FrozenImportCacheIn::new_in(alloc))
    }

    pub fn with_shared_verified(alloc: Alloc<'static>, shared: &'n dyn VerifiedTextCache) -> Self {
        Self(FrozenImportCacheIn::with_shared_in(alloc, Some(shared)))
    }
}

/// Transfers cell `cell` already lowered in `src` (with `src_keys`) directly into `dst` (with
/// `dst_keys`) in the same process: encodes each head with [`head_record::encode_in_process_into`]
/// into reusable `buf`, decodes into `&dst.tys` without `make_record_lives`, without `BZFZ`
/// framing, and without any BLAKE3 digest computations, then files keys, opaque origins, heads,
/// and soft-refused regions identically to [`file_frozen_cached`].
#[expect(clippy::too_many_arguments, reason = "in-process direct store-to-store cell transfer handles")]
pub(crate) fn transfer_cell_in_process<'n, N: NamesSource<'n>>(
    names: N,
    cell: Want,
    src: &Store<'n>,
    src_keys: &Keys,
    dst: &Store<'n>,
    dst_keys: &Keys,
    enc_scratch: &mut head_record::EncodeScratch<'static>,
    buf: &mut RecordBytes<'static>,
    cache: &FrozenImportCache<'n>,
    scratch: Alloc<'static>,
) -> Result<(), FreezeError> {

    let head_ats = want_heads(src, cell, scratch);
    let tys_before = dst.tys.view().len_now();
    let mut heads = with alloc = scratch { Covariant::new(CapVec::with_capacity(head_ats.len()), scratch) };
    let mut origins = Covariant::new(CapVec::new(), scratch);
    let mut refused_regions = Covariant::new(CapVec::new(), scratch);
    let origin = |key| opaque_origin(names, src_keys, src, key);
    for at in head_ats.iter().copied() {
        let rec = |error| FreezeError::failed(FreezeFailure::Record { want: cell, at, error });
        let head_ref = head_record::from_store(src, at).map_err(rec)?;
        if let RecordedRegions::Refused(kind) = RecordedRegions::of(src, at, head_ref) {
            with alloc = scratch { refused_regions.push((at, kind)); }
        }
        let text = head_ref.text();
        head_record::encode_in_process_into(head_ref, src.tys.view(), &origin, enc_scratch, buf).map_err(rec)?;
        let decoded = head_record::decode_with_origins_boxed_inline_verified(
            buf.as_slice(),
            text,
            &dst.tys,
            dst.tys.alloc(),
            &mut |s| dst.locals.keep_text(s),
            &mut |_, _, _, _, _| true,
            &mut |key, orig| {
                with alloc = scratch { origins.push((key, orig)); }
                Ok(())
            },
        )
        .map_err(rec)?;
        if let (HeadAt::Opaque(k), Head::Opaque { key, fn_, index, .. }) = (at, &*decoded) {
            if k == *key {
                with alloc = scratch { origins.push((*key, head_record::OpaqueOrigin { want: cell, owner: *fn_, index: *index })); }
            }
        }
        with alloc = scratch { heads.push((at, decoded)); }
    }
    let clash = |error| FreezeError::failed(FreezeFailure::Head { want: cell, error: HeadError::key(error) });
    for &(key, orig) in origins.iter() {
        if !dst.opaques.contains_key(&key) {
            dst_keys.item(orig.want.key()).map_err(clash)?;
            if let Some(Origin::Member { container, kind, name }) = src_keys.origin(orig.owner) {
                dst_keys.member(*container, *kind, name.as_ref()).map_err(clash)?;
            }
            dst.opaques.insert(key, (orig.owner, orig.index)).map_err(|error| FreezeError::rows(cell, error))?;
        }
    }
    let needs_members = matches!(cell, Want::MemberFn(..))
        || heads.iter().any(|(_, h)| matches!(&**h, Head::Trait { .. } | Head::Impl { .. }));
    let plan = ImportPlan::new(cell, &heads, None, scratch, scratch).map_err(|error| error.at(cell))?;
    if needs_members {
        cache.0.with_members(names, cell, None, None, |members| plan.file_keys(cell, members, dst_keys))?;
    } else {
        plan.file_keys(cell, &[], dst_keys)?;
    }
    file_named_items(cell, dst, dst_keys, &plan.items, tys_before, &mut |first| cache.0.key_beginning(names, None, first))?;
    dst.file_heads(names, cell, heads.into_items().map(|(at, h)| (at, blaze_own::Box::into_inner(h))))
        .map_err(|error| FreezeError::failed(FreezeFailure::Head { want: cell, error }))?;
    for &(at, kind) in refused_regions.iter() {
        dst.regions.file_unlaid(head_record::regions_key(at), kind, kind.name()).map_err(|error| FreezeError::rows(cell, error))?;
    }
    Ok(())
}

/// Import an already-frozen cell. A Bodies task has the record its Heads task published and
/// can only file it or report a typed error. The expected cell is checked before filing keys.
pub fn file_frozen<'n, N: NamesSource<'n>>(names: N, cell: Want, frozen: FrozenHead<'_>, store: &Store<'n>, keys: &Keys, scratch: Alloc<'static>) -> Result<(), FreezeError> {
    if frozen.want() != cell {
        return Err(FreezeError::failed(FreezeFailure::Read { want: cell, error: FrozenError::WrongCell { found: frozen.want() } }));
    }
    let members = if has_member_list(names, cell) { container_members(names, cell, scratch, frozen.imports) } else { OwnedVec::new_in(scratch) };
    let mut text_of = |at: HeadAt| fn_text(names, cell, &members, at);
    // Where the store's type table stands before the import: the nodes past it are this
    // record's ([`file_named_items`]).
    let tys_before = store.tys.view().len_now();
    let heads = match crate::front2::project::head_digest::import_with_opaque_origins_boxed(names, keys, store, &frozen, &mut text_of, store.tys.alloc(), scratch) {
        Ok(heads) => heads,
        // A record of another form (an old home): its regions read as `RecordForm` while the
        // error goes up, reported, and the cell is made again from text. Never migrated.
        Err(e) => {
            if let Some(FreezeFailure::Record { at, error, .. }) = e.failure() {
                if let Some(found) = head_record::form_of(error) {
                    store.regions.file_form(head_record::regions_key(*at), found).map_err(|error| FreezeError::rows(cell, error))?;
                }
            }
            return Err(e);
        }
    };
    file_frozen_finish(names, cell, store, keys, &frozen, &members, heads, tys_before, scratch, &mut |first| names.key_beginning(first))
}

/// As [`file_frozen`], reusing `cache`'s stretch-scoped sorted container members and verified
/// fn-text proofs across bodies checked against the same immutable `names` records.
pub fn file_frozen_cached<'n, N: NamesSource<'n>>(
    names: N,
    cell: Want,
    frozen: FrozenHead<'_>,
    store: &Store<'n>,
    keys: &Keys,
    cache: &FrozenImportCache<'n>,
    scratch: Alloc<'static>,
) -> Result<(), FreezeError> {
    file_frozen_cached_in(names, cell, frozen, store, keys, &cache.0, None, scratch)
}

fn file_frozen_cached_in<'n, N: NamesSource<'n>>(
    names: N,
    cell: Want,
    frozen: FrozenHead<'_>,
    store: &Store<'n>,
    keys: &Keys,
    cache: &FrozenImportCacheIn<'n, '_>,
    owner: Option<Want>,
    scratch: Alloc<'static>,
) -> Result<(), FreezeError> {
    if frozen.want() != cell {
        return Err(FreezeError::failed(FreezeFailure::Read { want: cell, error: FrozenError::WrongCell { found: frozen.want() } }));
    }
    cache.with_members(names, cell, owner, frozen.imports, |members| {
        let mut text_of = |at: HeadAt| fn_text_sorted(names, cell, members, at);
        let mut verify = |key, want_len, text_prefix, want, text| cache.verify_text(key, want_len, text_prefix, want, text);
        let tys_before = store.tys.view().len_now();
        let heads = match crate::front2::project::head_digest::import_with_opaque_origins_boxed_verified(
            names,
            keys,
            store,
            &frozen,
            &mut text_of,
            &mut verify,
            store.tys.alloc(),
            scratch,
        ) {
            Ok(heads) => heads,
            Err(e) => {
                if let Some(FreezeFailure::Record { at, error, .. }) = e.failure() {
                    if let Some(found) = head_record::form_of(error) {
                        store.regions.file_form(head_record::regions_key(*at), found).map_err(|error| FreezeError::rows(cell, error))?;
                    }
                }
                return Err(e);
            }
        };
        file_frozen_finish(names, cell, store, keys, &frozen, members, heads, tys_before, scratch, &mut |first| {
            cache.key_beginning(names, owner, first)
        })
    })
}

#[inline(never)]
#[expect(clippy::too_many_arguments, reason = "outlined tail of file_frozen to keep stack frame small")]
fn file_frozen_finish<'n>(
    names: impl NamesSource<'n>,
    cell: Want,
    store: &Store<'n>,
    keys: &Keys,
    frozen: &FrozenHead<'_>,
    members: &[MemberText<'_>],
    heads: Covariant<'static, CapVec<(HeadAt, blaze_own::Box<Head<'n>, Alloc<'static>>)>>,
    tys_before: usize,
    scratch: Alloc<'static>,
    lookup_beginning: &mut dyn FnMut([u8; 16]) -> Option<LibKey>,
) -> Result<(), FreezeError> {
    let entries;
    let local;
    let refused = if let Some(imports) = frozen.imports {
        entries = imports.entries.pin();
        let slot = entries.get_or_insert(cell, std::sync::OnceLock::new());
        // Only inspect decoded, immutable head fields under OnceLock. Resolving names,
        // recording reads and interning types never happen inside the initializer.
        let plan = slot.get_or_init(|| {
            #[cfg(test)]
            imports.builds.fetch_add(1, core::sync::atomic::Ordering::Relaxed);
            ImportPlan::new(cell, &heads, Some(frozen), scratch, imports.alloc)
        }).as_ref().map_err(|error| error.at(cell))?;
        plan.file_keys(cell, members, keys)?;
        file_named_items(cell, store, keys, &plan.items, tys_before, lookup_beginning)?;
        plan.refused.as_slice()
    } else {
        local = ImportPlan::new(cell, &heads, Some(frozen), scratch, scratch).map_err(|error| error.at(cell))?;
        local.file_keys(cell, members, keys)?;
        file_named_items(cell, store, keys, &local.items, tys_before, lookup_beginning)?;
        local.refused.as_slice()
    };
    store.file_heads(names, cell, heads.into_items().map(|(at, h)| (at, blaze_own::Box::into_inner(h)))).map_err(|error| FreezeError::failed(FreezeFailure::Head { want: cell, error }))?;
    // The same step files each soft refusal into the store's regions: a reader is told its
    // kind by name, as in the store that made it, never `NoHead`.
    for &(key, kind) in refused {
        store.regions.file_unlaid(key, kind, kind.name()).map_err(|error| FreezeError::rows(cell, error))?;
    }
    Ok(())
}

/// One member of a cell's container as the names library lists it (a macro call left out):
/// its key by the kind its head files it as, its kind, name and text.
#[derive(Clone, Copy)]
struct MemberText<'n> {
    key: ItemKey,
    kind: MemberKind,
    name: &'n str,
    text: &'n str,
}

/// Inspect the item kind outside the cache so the Item dependency is always recorded.
fn has_member_list<'n, N: NamesSource<'n>>(names: N, cell: Want) -> bool {
    match cell {
        Want::MemberFn(..) | Want::Impl(_) | Want::Members(_) => true,
        Want::Head(lib) => names.kind_of_item(lib) == Some(ItemKind::Trait),
        Want::Adt(_) | Want::Fn(_) => false,
    }
}

/// The members of a trait or impl identified by [`has_member_list`], filtered to
/// only the members and texts needed by [`fn_text`] and [`ImportPlan::file_keys`].
fn container_members<'n, 'a, N: NamesSource<'n>>(
    names: N, cell: Want, alloc: Alloc<'a>, imports: Option<&FrozenImportPlans>,
) -> OwnedVec<'a, MemberText<'n>> {
    let mut out = OwnedVec::new_in(alloc);
    let container = checker_of(cell.key());
    let key_of = |kind, name: &str| match imports {
        Some(plans) => plans.member_key(container, kind, name),
        None => member_key_of(container, kind, name),
    };
    match cell {
        Want::MemberFn(_, target_fn) => {
            names.each_member_matching(
                cell.key(),
                &mut |kind, name| {
                    if kind == ItemKind::Function && name.is_some_and(|n| key_of(MemberKind::Fn, n) == target_fn) {
                        MemberWant::WithText
                    } else {
                        MemberWant::Skip
                    }
                },
                &mut |m| {
                    let Some(name) = m.name else { return };
                    out.push_in(MemberText { key: target_fn, kind: MemberKind::Fn, name, text: m.text });
                },
            );
        }
        Want::Impl(_) | Want::Head(_) | Want::Members(_) => {
            let is_impl = matches!(cell, Want::Impl(_));
            let signatures = matches!(cell, Want::Members(_));
            names.each_member_matching(
                cell.key(),
                &mut |kind, name| {
                    if name.is_none() {
                        return MemberWant::Skip;
                    }
                    match member_kind(kind) {
                        Some(MemberKind::Const) if is_impl || signatures => MemberWant::WithText,
                        Some(MemberKind::Fn) if signatures => MemberWant::WithText,
                        Some(MemberKind::Type) if is_impl => MemberWant::Skip,
                        Some(MemberKind::Fn | MemberKind::Const | MemberKind::Type) => MemberWant::NameOnly,
                        Some(MemberKind::Ctor | MemberKind::Anon) | None => MemberWant::Skip,
                    }
                },
                &mut |m| {
                    let (Some(kind), Some(name)) = (member_kind(m.kind), m.name) else { return };
                    out.push_in(MemberText { key: key_of(kind, name), kind, name, text: m.text });
                },
            );
        }
        Want::Adt(_) | Want::Fn(_) => {}
    }
    out
}

/// The text fn head `at` of `cell`'s record was made from (head_record.rs checks it by its
/// digest): an item fn's, const's or static's own text; a member fn's or constant's as the
/// names library lists it. `None` (refused by the decoder as `NoText`) for a text the head
/// made itself: an ADT's field default's (heads.rs `Store::adt`, `const _: T = v;`).
fn fn_text<'n, N: NamesSource<'n>>(names: N, cell: Want, members: &[MemberText<'n>], at: HeadAt) -> Option<&'n str> {
    let HeadAt::Fn(k) = at else { return None };
    if let Want::Fn(lib) = cell {
        if checker_of(lib) == k {
            return names.seeded_text_of(lib).map(|t| t.text);
        }
    }
    members.iter().find(|m| m.key == k && m.kind != MemberKind::Type).map(|m| m.text)
}

fn fn_text_sorted<'n, N: NamesSource<'n>>(names: N, cell: Want, members: &[MemberText<'n>], at: HeadAt) -> Option<&'n str> {
    let HeadAt::Fn(k) = at else { return None };
    if let Want::Fn(lib) = cell {
        if checker_of(lib) == k {
            return names.seeded_text_of(lib).map(|t| t.text);
        }
    }
    members.binary_search_by_key(&(k, true), |m| (m.key, m.kind != MemberKind::Type)).ok().and_then(|i| members.get(i)).map(|m| m.text)
}

/// A function pointer's code identity consumes the target's definition even when
/// evaluation never calls it. A seeded member borrows its text from the head, so
/// fetching the string alone would bypass the names view. `source_member` resolves
/// cfg alternatives by the text the seeded head actually carries.
pub(crate) fn member_definition<'n, N: NamesSource<'n>>(names: N, keys: &Keys, item: ItemKey, head: &crate::front2::heads::FnHead<'n>) -> &'n str {
    if matches!(keys.origin(item), Some(crate::front2::keys::Origin::Member { kind: MemberKind::Fn | MemberKind::Const, .. })) {
        match keys.source_member(names, item, head.text) {
            Some((_, member)) => names.read_member_body(member.key, member.written_by),
            None => names.gap("the source member of a function pointer's code identity", Some(head.lib)),
        }
    }
    head.text
}

// Share only the pure key derivation. Each names view still chooses its own
// members and text, including cfg alternatives and recorded reads.
#[derive(PartialEq, Eq, Hash)]
struct MemberIdentity<S>(ItemKey, MemberKind, S);

type OwnedMember = MemberIdentity<blaze_own::String<SharedAlloc<'static>>>;

impl blaze_hash::Equivalent<OwnedMember> for MemberIdentity<&str> {
    fn equivalent(&self, other: &OwnedMember) -> bool {
        self.0 == other.0 && self.1 == other.1 && self.2 == other.2.as_str()
    }
}

/// One table per immutable request. A Want identifies a frozen cell, not a source
/// file. No plan borrows a worker's records, arena, type table or read recorder.
pub struct FrozenImportPlans {
    _expansions: blaze_scope::expansions::verification::Request,
    member_keys: blaze_core::SharedMap<OwnedMember, std::sync::OnceLock<ItemKey>, SharedAlloc<'static>>,
    entries: blaze_core::SharedMap<Want, std::sync::OnceLock<Result<ImportPlan<SharedAlloc<'static>>, PlanError>>, SharedAlloc<'static>>,
    alloc: SharedAlloc<'static>,
    #[cfg(test)]
    builds: core::sync::atomic::AtomicU32,
}

impl FrozenImportPlans {
    fn member_key(&self, container: ItemKey, kind: MemberKind, name: &str) -> ItemKey {
        let keys = self.member_keys.pin();
        let slot = keys.get_or_insert_with(&MemberIdentity(container, kind, name), |id| {
            (MemberIdentity(id.0, id.1, blaze_own::String::from_str_in(id.2, self.alloc)), std::sync::OnceLock::new())
        });
        *slot.get_or_init(|| member_key_of(container, kind, name))
    }

    pub fn new(alloc: SharedAlloc<'static>) -> Self {
        Self {
            _expansions: blaze_scope::expansions::verification::Request::new(alloc),
            member_keys: blaze_core::SharedMap::new_in("ladder.frozen member keys", alloc),
            entries: blaze_core::SharedMap::new_in("ladder.frozen import plans", alloc),
            alloc,
            #[cfg(test)]
            builds: core::sync::atomic::AtomicU32::new(0),
        }
    }
}

#[derive(Clone, Copy)]
enum NamedItem {
    Direct(LibKey),
    Beginning(ItemKey),
}

#[derive(Clone, Copy)]
struct PlanError {
    at: HeadAt,
    what: &'static str,
}

impl PlanError {
    fn at(self, want: Want) -> FreezeError {
        FreezeError::failed(FreezeFailure::Record { want, at: self.at, error: HeadRecordError::Shape { what: self.what } })
    }
}

/// Only the frozen head determines these operations. In particular we cache a
/// prefix *question*, never an answer from the first reader's scope.
struct ImportPlan<A: core::alloc::Allocator + Copy> {
    members: SharedVec<(MemberKind, ItemKey), A>,
    items: SharedVec<NamedItem, A>,
    ctor: Option<ItemKey>,
    defaults: SharedVec<(ItemKey, blaze_own::String<A>), A>,
    refused: SharedVec<(ItemKey, head_record::Unlaid), A>,
}

impl<A: core::alloc::Allocator + Copy> ImportPlan<A> {
    fn new(
        cell: Want,
        heads: &[(HeadAt, blaze_own::Box<Head<'_>, Alloc<'static>>)],
        frozen: Option<&FrozenHead<'_>>,
        scratch: Alloc<'static>,
        alloc: A,
    ) -> Result<Self, PlanError> {
        let mut plan = Self {
            members: SharedVec::new_in(alloc),
            items: SharedVec::new_in(alloc),
            ctor: None,
            defaults: SharedVec::new_in(alloc),
            refused: SharedVec::new_in(alloc),
        };
        if let Some(frozen) = frozen {
            for ((at, head), e) in heads.iter().zip(frozen.heads()) {
                let h = (**head).as_ref();
                let fits = match e.recorded {
                    RecordedRegions::None => !h.holds_regions(),
                    RecordedRegions::Laid => h.regions().is_some(),
                    RecordedRegions::Refused(kind) => {
                        plan.refused.push_in((head_record::regions_key(e.at), kind));
                        h.holds_regions() && h.regions().is_none()
                    }
                };
                if !fits {
                    return Err(PlanError { at: *at, what: "a head's recorded regions disagree with its record (D148, form 11)" });
                }
            }
        }
        for (at, head) in heads {
            match &**head {
                Head::Impl { head, preds, .. } => {
                    plan.members.extend_in(head.fns.iter().map(|(_, k)| (MemberKind::Fn, *k)));
                    plan.members.extend_in(head.consts.iter().map(|(_, k)| (MemberKind::Const, *k)));
                    if let Some(t) = head.trait_ {
                        plan.items.push_in(NamedItem::Beginning(t));
                    }
                    if let Some(p) = preds {
                        plan.clauses(&p.clauses);
                    }
                }
                Head::Trait { head, extra, supers, preds, assoc_side, .. } => {
                    plan.members.extend_in(head.fns.iter().map(|(_, k)| (MemberKind::Fn, *k)));
                    plan.items.extend_in(supers.iter().map(|(lib, _)| NamedItem::Direct(*lib)));
                    if let Some(x) = extra {
                        plan.members.extend_in(x.assoc.iter().map(|a| (MemberKind::Type, a.item)));
                        plan.members.extend_in(x.consts.iter().map(|(_, k)| (MemberKind::Const, *k)));
                        plan.clauses(&x.supertraits);
                    }
                    if let Some(p) = preds {
                        plan.clauses(&p.clauses);
                    }
                    for side in assoc_side.iter() {
                        if let Some(b) = &side.bounds {
                            plan.clauses(&b.clauses);
                        }
                    }
                }
                Head::Adt { row, preds, field_defaults, .. } => {
                    if row.kind == blaze_typeck::AdtKind::Enum {
                        plan.items.extend_in(row.variants.iter().map(|v| NamedItem::Beginning(v.key)));
                    } else {
                        plan.ctor = Some(member_key_of(checker_of(cell.key()), MemberKind::Ctor, ""));
                    }
                    field_defaults_for_plan(*at, checker_of(cell.key()), row, field_defaults, heads, scratch, &mut plan.defaults, alloc)?;
                    if let Some(p) = preds {
                        plan.clauses(&p.clauses);
                    }
                }
                Head::Fn { preds, .. } | Head::Opaque { preds, .. } => {
                    if let Some(p) = preds {
                        plan.clauses(&p.clauses);
                    }
                }
                Head::TraitAlias { head, .. } => {
                    plan.items.extend_in(head.traits.iter().map(|(lib, _)| NamedItem::Direct(*lib)));
                    plan.clauses(&head.clauses);
                }
                Head::Ctor { .. } | Head::Alias { .. } | Head::AliasRefused { .. } | Head::FnRefused { .. } => {}
            }
            if let (Want::MemberFn(..), HeadAt::Fn(k), Head::Fn { .. } | Head::FnRefused { .. }) = (cell, *at, &**head) {
                plan.members.push_in((MemberKind::Fn, k));
            }
        }
        plan.members.sort_unstable();
        Ok(plan)
    }

    fn clauses(&mut self, clauses: &[blaze_typeck::PClause]) {
        use blaze_typeck::PClause;
        for c in clauses {
            match *c {
                PClause::Trait { trait_, .. } | PClause::Projection { trait_, .. } | PClause::ForFields { trait_, .. } => {
                    self.items.push_in(NamedItem::Beginning(trait_));
                }
                PClause::Const { .. } | PClause::TypeOutlives { .. } | PClause::RegionOutlives { .. } | PClause::RowLacks { .. } => {}
            }
        }
    }

    fn file_keys(&self, cell: Want, members: &[MemberText<'_>], keys: &Keys) -> Result<(), FreezeError> {
        let container = checker_of(cell.key());
        let clash = |error| FreezeError::failed(FreezeFailure::Head { want: cell, error: HeadError::key(error) });
        keys.item(cell.key()).map_err(clash)?;
        // Replay derived keys into every destination. Keys still checks the full
        // origin, including when the destination already holds the checker key.
        if let Some(ctor) = self.ctor {
            keys.file_member(ctor, container, MemberKind::Ctor, "").map_err(clash)?;
        }
        for (key, name) in self.defaults.iter() {
            keys.file_member(*key, container, MemberKind::Anon, name.as_str()).map_err(clash)?;
        }
        // Retain the importing scope's order and names (including cfg selection).
        for m in members {
            if self.members.binary_search(&(m.kind, m.key)).is_ok() {
                keys.file_member(m.key, container, m.kind, m.name).map_err(clash)?;
            }
        }
        Ok(())
    }
}

/// The library key of each ADT and fn an imported record's types name (the store's type nodes
/// past `from`, which the import added), filed in the body's `keys` as lowering the head would
/// have filed it when it resolved the path that names it. Found through the IMPORT's names
/// (the seed's), so the body's read list gets no `Names(Beginning)` row per item named: the
/// key's library key is a function of the head's record, whose fact the body reads already
/// (its bytes name the item by checker key; a second key of those 16 bytes is refused as
/// `KeysBeginAlike` wherever it is met). Without it a body over frozen heads asked
/// `Keys::library_in` of each such item through its own recorded view (buckets.rs
/// `coherence_wants` and `inherent_crates`, `facts.library`): 41 reads more than the lowering
/// store on a 40-link method chain (front2 tables/enter_once_tests.rs, 2026-11-21).
fn file_named_items<'n>(
    cell: Want,
    store: &Store<'n>,
    keys: &Keys,
    items: &[NamedItem],
    from: usize,
    lookup_beginning: &mut dyn FnMut([u8; 16]) -> Option<LibKey>,
) -> Result<(), FreezeError> {
    let clash = |error| FreezeError::failed(FreezeFailure::Head { want: cell, error: HeadError::key(error) });
    let mut file_key = |k: ItemKey| -> Result<(), FreezeError> {
        // An origin is a memo of the answer, not evidence that this importer
        // read the prefix. In particular, a predicate's trait can already be
        // filed by another head or by constant evaluation. Resolve through
        // the recording boundary even then. Synthetic members have no item
        // row and their identity comes from their container instead.
        if matches!(keys.origin(k), Some(Origin::Member { .. })) {
            return Ok(());
        }
        // A key no item row begins with (a body-local item, a member) stays unfiled: its
        // origin is the body's, filed where it is lowered.
        let Some(lib) = lookup_beginning(k.0.to_be_bytes()) else { return Ok(()) };
        keys.item(lib).map_err(clash)?;
        Ok(())
    };
    let view = store.tys.view();
    // PortableTys deduplicates against the receiving store. Only its own new
    // nodes require filing, independent of the first worker's type numbering.
    use blaze_typeck::PNode;
    for node in view.nodes().skip(from) {
        let k = match *node {
            PNode::Adt(k, _)
            | PNode::FnDef(k, _)
            | PNode::Foreign(k)
            | PNode::ExTrait(k, _)
            | PNode::ExAuto(k)
            | PNode::Alias { trait_: k, .. }
            | PNode::ExProj { trait_: k, .. } => k,
            PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_) | PNode::Str | PNode::Never
            | PNode::Tuple(_) | PNode::Record(..) | PNode::Union(_) | PNode::Ref(..) | PNode::OutRef(_) | PNode::Ptr(..)
            | PNode::Array(..) | PNode::Slice(_) | PNode::Pat(..) | PNode::FnPtr(..) | PNode::Closure { .. } | PNode::Future(..)
            | PNode::Coroutine { .. } | PNode::Param(_) | PNode::Opaque(..) | PNode::Infer | PNode::Error
            | PNode::ConstValue { .. } | PNode::ConstParam(_) | PNode::Dynamic(_) => continue,
        };
        file_key(k)?;
    }
    for &item in items {
        match item {
            NamedItem::Direct(lib) => { keys.item(lib).map_err(clash)?; }
            NamedItem::Beginning(k) => file_key(k)?,
        }
    }
    Ok(())
}

/// The origin of each field default (RFC 3681) of the ADT `container` a record brought: the
/// member `Anon` whose name is heads.rs `field_default_name` of the field's place and its
/// anonymous constant's text, as `Store::adt` filed it where the head was made. Its fn head
/// comes in the same record (head_digest.rs `want_heads`); without its origin, the default's
/// lowering (body.rs `lower_member`) found a head filed as no member (CI run 46051980331:
/// `bgit::cli::BGIT_CLI`'s `FlagSpec { long: .., .. }` over bstd's imported `FlagSpec`).
/// A default whose head is not in the record, or whose key is not the one its name gives (a
/// record made under another naming), is refused by name, never filed under a guessed name.
#[expect(clippy::too_many_arguments, reason = "the parts of one ADT head and the record it came in")]
fn field_defaults_for_plan<A: core::alloc::Allocator + Copy>(
    at: HeadAt,
    container: ItemKey,
    row: &crate::front2::heads::AdtRow,
    field_defaults: &[Option<ItemKey>],
    heads: &[(HeadAt, blaze_own::Box<Head<'_>, Alloc<'static>>)],
    scratch: Alloc<'static>,
    defaults: &mut SharedVec<(ItemKey, blaze_own::String<A>), A>,
    alloc: A,
) -> Result<(), PlanError> {
    if field_defaults.is_empty() {
        return Ok(());
    }
    let mut texts = blaze_hash::Map::new(blaze_hash::MapOpts { hasher: blaze_hash::FixedState, alloc: scratch, capacity: None });
    for (at, h) in heads {
        if let (HeadAt::Fn(k), Head::Fn { head, .. }) = (*at, &**h) {
            texts.entry(k).or_insert(head.text);
        }
    }
    let shape = |what| PlanError { at, what };
    for (vi, variant) in row.variants.iter().enumerate() {
        for (j, i) in variant.fields.range().enumerate() {
            let Some(dk) = *field_defaults.get(i).ok_or(shape("an ADT's field defaults hold fewer rows than its fields"))? else { continue };
            let text = texts.get(&dk).copied()
                .ok_or(shape("an ADT's field default has no fn head in the ADT's record (head_digest.rs `want_heads`)"))?;
            let name = crate::front2::heads::field_default_name(vi, j, text, scratch);
            if member_key_of(container, MemberKind::Anon, name.as_str()) != dk {
                return Err(shape("an ADT's field default's key is not the one its place and text name (heads.rs `field_default_name`)"));
            }
            defaults.push_in((dk, blaze_own::String::from_str_in(name.as_str(), alloc)));
        }
    }
    Ok(())
}

fn frozen_field<const N: usize>(bytes: &[u8], start: usize) -> Result<[u8; N], FrozenError> {
    let short = FrozenError::Short { what: "a frozen head field" };
    bytes.get(start..).and_then(|rest| rest.get(..N)).ok_or(short)?.try_into().map_err(|_| short)
}

/// A frozen head read in place: checked once ([`FrozenHead::read`]), then its heads borrowed.
#[derive(Clone, Copy)]
pub struct FrozenHead<'b> {
    bytes: &'b [u8],
    want: Want,
    count: usize,
    imports: Option<&'b FrozenImportPlans>,
}

/// One head of a frozen head, borrowed from it.
#[derive(Clone, Copy)]
pub struct FrozenEntry<'b> {
    pub at: HeadAt,
    /// Its reader digest (head_record.rs `reader_digest`).
    pub meaning: ContentId,
    /// Its regions digest (head_record.rs `regions_digest`): moved by a lifetime-only edit too.
    pub regions: ContentId,
    /// Its head record (`BZHD`), read by head_record.rs `decode`.
    pub record: &'b [u8],
    /// What it is recorded with of its regions (form 11).
    pub recorded: RecordedRegions,
}

impl<'b> FrozenHead<'b> {
    /// Use one immutable request's plans. As with the request's frozen byte table,
    /// every full Want (including its defining unit) must identify one record.
    pub fn with_imports(mut self, imports: &'b FrozenImportPlans) -> Self {
        self.imports = Some(imports);
        self
    }

    /// `bytes` checked as a frozen head: its header, every entry's tag, and the records back
    /// to back to the end. Nothing is copied.
    pub fn read(bytes: &'b [u8]) -> Result<FrozenHead<'b>, FrozenError> {
        let header = bytes.get(..HEADER).ok_or(FrozenError::Short { what: "the header" })?;
        if frozen_field::<4>(header, 0)? != MAGIC {
            return Err(FrozenError::NotThisRecord);
        }
        let found = u32::from_le_bytes(frozen_field(header, 4)?);
        if found != VERSION {
            return Err(FrozenError::Version { found });
        }
        let want = want_of(&frozen_field(header, 8)?)?;
        let count = u32::from_le_bytes(frozen_field(header, 8 + WANT_BYTES)?);
        let short = FrozenError::Short { what: "the directory" };
        let n = usize::try_from(count).map_err(|_| short)?;
        let dir_end = n.checked_mul(ENTRY).and_then(|n| n.checked_add(HEADER)).ok_or(short)?;
        if dir_end > bytes.len() {
            return Err(FrozenError::Short { what: "the directory" });
        }
        let frozen = FrozenHead { bytes, want, count: n, imports: None };
        let mut next = 0u32;
        for (i, index) in (0..count).zip(0..n) {
            let (_, offset, len, _) = frozen.entry_raw(index)?;
            if offset != next {
                return Err(FrozenError::Order { entry: i });
            }
            next = offset.checked_add(len).ok_or(FrozenError::Short { what: "a head's record" })?;
        }
        let end = usize::try_from(next).ok().and_then(|n| n.checked_add(dir_end)).ok_or(FrozenError::Short { what: "the records" })?;
        if end > bytes.len() {
            return Err(FrozenError::Short { what: "the records" });
        }
        if end < bytes.len() {
            return Err(FrozenError::Trailing { at: end });
        }
        Ok(frozen)
    }

    /// Validate the tag and payload span without touching either digest.
    fn entry_raw(&self, i: usize) -> Result<(HeadAt, u32, u32, RecordedRegions), FrozenError> {
        // The directory size was checked before iterating indices below count.
        let start = HEADER + i * ENTRY;
        let at = at_of(&frozen_field(self.bytes, start)?)?;
        let tail = start + AT_BYTES + 64;
        let offset = u32::from_le_bytes(frozen_field(self.bytes, tail)?);
        let len = u32::from_le_bytes(frozen_field(self.bytes, tail + 4)?);
        let state = frozen_field::<RECORDED>(self.bytes, tail + 8)?;
        let [byte, ..] = state;
        let recorded = RecordedRegions::of_bytes(state).ok_or(FrozenError::Byte {
            what: "a head's recorded regions (its kind byte, or the detail after it)", byte,
        })?;
        Ok((at, offset, len, recorded))
    }

    /// Digest-only reads need neither the payload span nor the decoded tag.
    fn entry_id(&self, i: usize, field: usize) -> Option<ContentId> {
        let at = HEADER + i * ENTRY + field;
        Some(ContentId(self.bytes.get(at..at + 32)?.try_into().ok()?))
    }

    /// Transfer the proof with an exact copy when the table outlives its producer.
    pub(super) fn copy_in<'a>(&self, alloc: Alloc<'a>) -> OwnedHead<'a> {
        let mut bytes = RecordBytes::with_capacity_in(self.bytes.len(), alloc);
        bytes.extend_from_slice(self.bytes);
        OwnedHead { bytes, want: self.want, count: self.count }
    }

    /// The want (the item's cell) it is the frozen head of.
    pub fn want(&self) -> Want {
        self.want
    }

    /// Its bytes, as written.
    pub fn bytes(&self) -> &'b [u8] {
        self.bytes
    }

    /// Its heads in order.
    pub fn heads(&self) -> impl Iterator<Item = FrozenEntry<'b>> + '_ {
        let payload = HEADER + self.count * ENTRY;
        // read verified every tag, span and digest width in these immutable bytes.
        (0..self.count).map_while(move |i| {
            let (at, offset, len, recorded) = self.entry_raw(i).ok()?;
            let from = payload.checked_add(usize::try_from(offset).ok()?)?;
            let end = from.checked_add(usize::try_from(len).ok()?)?;
            let record = self.bytes.get(from..end)?;
            let meaning = self.entry_id(i, AT_BYTES)?;
            let regions = self.entry_id(i, AT_BYTES + 32)?;
            Some(FrozenEntry { at, meaning, regions, record, recorded })
        })
    }

    /// What the item's heads say of their lifetimes: their regions digests by the same formula
    /// as [`FrozenHead::meaning`]. A lifetime-only edit moves it and not `meaning`; the borrow
    /// verdict of a reader keys on it.
    pub fn regions(&self) -> ContentId {
        digest_of_heads(self.count, (0..self.count).map_while(|i| self.entry_id(i, AT_BYTES + 32)))
    }

    /// What the item's heads mean: their reader digests by the `Signature` out's formula
    /// (head_digest.rs `digest_of_heads`), so equal to `want_digest` of the same item made in
    /// any store. Its cell's digest: what a reader of the cell records.
    pub fn meaning(&self) -> ContentId {
        digest_of_heads(self.count, (0..self.count).map_while(|i| self.entry_id(i, AT_BYTES)))
    }
}

/// The heads of `frozen` read into `tys`, a body's own type table: each record's terms
/// interned there in one pass (head_record.rs `decode`, linear in the record), so equal
/// structure is an equal `PTy` of `tys`. A fn head is checked against its item's text, which
/// `text_of` hands (the body has it: it lowers bodies from it). Through a shared borrow of
/// `tys` (head_record.rs `decode`): a table over stable columns, read by a live view while
/// this imports into it.
pub fn import<'n, 'a>(
    frozen: &FrozenHead<'_>,
    text_of: &mut dyn FnMut(HeadAt) -> Option<&'n str>,
    tys: &PortableTys<'_>,
    alloc: Alloc<'static>,
    out: Alloc<'a>,
) -> Result<Covariant<'a, CapVec<(HeadAt, Head<'n>)>>, FreezeError> {
    let want = frozen.want();
    let mut heads = Covariant::new(CapVec::new(), out);
    for e in frozen.heads() {
        let text = match e.at {
            HeadAt::Fn(_) => text_of(e.at),
            HeadAt::Adt(_) | HeadAt::Ctor(_) | HeadAt::Trait(_) | HeadAt::Impl(_)
            | HeadAt::Alias(_) | HeadAt::TraitAlias(_) | HeadAt::Opaque(_) => None,
        };
        let head = head_record::decode(e.record, text, tys, alloc).map_err(|error| FreezeError::failed(FreezeFailure::Record { want, at: e.at, error }))?;
        with alloc = out { heads.push((e.at, head)); }
    }
    Ok(heads)
}

/// Where a body's view reads heads from (lane VW, front2/tables/view.rs): by cell, as a frozen
/// head. A strategy is a type parameter at this one seam (rule 78), each tested equal
/// (head_tests.rs `the_two_sources_answer_alike`):
/// - [`StoreHeads`]: today's per-job store, each cell made in it and exported;
/// - [`FrozenHeads`]: each cell frozen alone ([`freeze`]);
/// - [`SeededHeads`]: each cell frozen in a store seeded from the others ([`freeze_seeded`]).
pub trait HeadSource {
    /// The frozen head of cell `want` ([`cell_of`]), made on first ask.
    fn frozen(&mut self, want: Want) -> Result<FrozenHead<'_>, FreezeError>;
    /// Whether cell `want` is being made by this source now (up the stack of a
    /// [`freeze_seeded`] that asked it): its record cannot be asked for, so a seeded store
    /// lowers what it needs of it (a source may count each such answer).
    fn open(&mut self, want: Want) -> bool;
}

/// A [`HeadSource`] a [`freeze_seeded`] asks for the value of a constant a head's type holds.
pub trait ConstSource<'n>: HeadSource {
    /// Only name-free primitive expressions. Cast targets need a binding
    /// lookup by each owner and are deliberately outside this memo.
    fn primitive(&mut self, ask: &crate::front2::anon::Ask) -> Option<u128> {
        crate::front2::consts::primitive_bits(&ask.text, ask.ty)
    }
    /// Constant `c` evaluated and its bits filed in `store` ([`ConstValues::eval`]).
    fn eval_const(&mut self, store: &mut Store<'n>, keys: &mut Keys, c: LibKey) -> Result<(), ConstRefused>;
}

/// The digest seen for each cell of `reads` ([`Frozen::reads`]), from `source`: a head task's
/// read list (blaze-engine `Done::reads`, each cell named there as a `CellId`).
pub fn reads_seen<'a, H: HeadSource>(reads: &[Want], source: &mut H, alloc: Alloc<'a>) -> Result<Covariant<'a, CapVec<(Want, ContentId)>>, FreezeError> {
    let mut out = with alloc = alloc { Covariant::new(CapVec::with_capacity(reads.len()), alloc) };
    for w in reads.iter().copied() {
        let meaning = source.frozen(w)?.meaning();
        with alloc = alloc { out.push((w, meaning)); }
    }
    Ok(out)
}

/// The domain of a head task's source: its item's whole text.
const HEAD_SOURCE: &str = "blaze head task source: item text";
/// The domain of a head task's source when its item has no text (the task fails `NoText`).
const HEAD_NO_TEXT: &str = "blaze head task source: no text, by cell";

/// One head task's result, in the shape of blaze-engine `Done` (engine.rs): a failed head is a
/// result too, carrying its typed reason, its `out` [`ABSENT`] and its `defines` and `reads`
/// empty (invariant 7: its row is the failure).
#[derive(Debug)]
pub struct HeadDone<'a> {
    /// The cell's [`signature_name`] ([`cell_id`]).
    pub name: Name,
    /// The CLI's planned key, or the standalone task's key from the item's text.
    pub key: Key,
    /// The frozen head's [`FrozenHead::meaning`]: what a reader of the cell records.
    pub out: ContentId,
    /// The frozen head's bytes (the `BZFZ` form), empty when failed.
    pub bytes: RecordBytes<'a>,
    /// The one cell it defines (part 0, [`cell_id`]) and its digest, `out`.
    pub defines: Covariant<'a, CapVec<(Cell, ContentId)>>,
    /// Each other head cell its making read and the meaning seen there ([`reads_seen`]),
    /// sorted by cell id. The names library's answers are not here (module docs, `Frozen::reads`).
    pub reads: Covariant<'a, CapVec<(CellId, ContentId)>>,
    pub failed: Option<FreezeError>,
}

/// The head task of cell `want` (a [`cell_of`] want): its key from its item's text and the
/// caller's per-kind `tool`, then its frozen head from `source` (made there on first ask, so a
/// cell is lowered once whatever order the tasks run in, its needs read from the source's kept
/// records). A pure function of the names, the cell and what `source` answers.
pub fn head_task<'n, 'a, N: NamesSource<'n>, H: HeadCells>(names: N, source: &mut H, want: Want, tool: Tool, alloc: Alloc<'a>) -> HeadDone<'a> {
    let id = cell_id(want);
    let text = names.seeded_text_of(want.key()).map(|t| t.text);
    let from = match text {
        Some(t) => key::digest(HEAD_SOURCE, t.as_bytes()),
        None => key::digest(HEAD_NO_TEXT, &want_bytes(want)),
    };
    let key = key::task_key(tool, id.of, &from);
    head_result(source, want, id, key, text.is_some(), alloc)
}

/// A planned CLI task already has the source key from its physical file's outline.
/// Checking for the row here lets the producer report a missing definition on either path.
pub fn head_task_with_key<'n, 'a, N: NamesSource<'n>, H: HeadCells>(names: N, source: &mut H, want: Want, key: Key, alloc: Alloc<'a>) -> HeadDone<'a> {
    head_result(source, want, cell_id(want), key, names.seeded_text_of(want.key()).is_some(), alloc)
}

fn head_result<'a, H: HeadCells>(source: &mut H, want: Want, id: CellId, key: Key, has_text: bool, alloc: Alloc<'a>) -> HeadDone<'a> {
    let made = if has_text {
        head_task_made(source, want, id, alloc)
    } else {
        Err(FreezeError::failed(FreezeFailure::NoText { want }))
    };
    match made {
        Ok((out, bytes, defines, reads)) => HeadDone { name: id.of, key, out, bytes, defines, reads, failed: None },
        Err(e) => HeadDone {
            name: id.of,
            key,
            out: ABSENT,
            bytes: RecordBytes::new_in(alloc),
            defines: Covariant::new(CapVec::new(), alloc),
            reads: Covariant::new(CapVec::new(), alloc),
            failed: Some(e),
        },
    }
}

type HeadTaskMade<'a> = (ContentId, RecordBytes<'a>, Covariant<'a, CapVec<(Cell, ContentId)>>, Covariant<'a, CapVec<(CellId, ContentId)>>);

/// What [`head_task`] made of `want`: its meaning, bytes, defines and sorted reads.
fn head_task_made<'a, H: HeadCells>(
    source: &mut H,
    want: Want,
    id: CellId,
    alloc: Alloc<'a>,
) -> Result<HeadTaskMade<'a>, FreezeError> {
    let (frozen, read) = source.cell(want)?;
    let out = frozen.meaning();
    let mut bytes = RecordBytes::with_capacity_in(frozen.bytes().len(), alloc);
    bytes.extend_from_slice(frozen.bytes());
    let (wants, values) = with alloc = alloc {
        let wants = Covariant::new(CapVec::from_slice(read.heads), alloc);
        let mut values = Covariant::new(CapVec::with_capacity(read.consts.len()), alloc);
        values.extend_from_iter(read.consts.iter().map(|(c, bits)| (const_value_cell(*c), const_value_digest(*bits))));
        (wants, values)
    };
    let seen = reads_seen(&wants, source, alloc)?;
    let mut reads = with alloc = alloc {
        let mut reads = Covariant::new(CapVec::with_capacity(seen.len() + values.len()), alloc);
        reads.extend_from_iter(seen.iter().map(|(w, c)| (cell_id(*w), *c)));
        reads.extend_from_slice(&values);
        reads
    };
    reads.sort_unstable();
    crate::guarded::dedup_sorted(&mut reads);
    let defines = with alloc = alloc { Covariant::new(CapVec::from_slice(&[(id.cell, out)]), alloc) };
    Ok((out, bytes, defines, reads))
}

/// Never separate a checked directory from the immutable buffer it describes.
pub(super) struct OwnedHead<'a> {
    bytes: RecordBytes<'a>,
    want: Want,
    count: usize,
}

impl<'a> OwnedHead<'a> {
    fn read(want: Want, bytes: RecordBytes<'a>) -> Result<Self, FreezeError> {
        let frozen = FrozenHead::read(&bytes).map_err(|error| FreezeError::failed(FreezeFailure::Read { want, error }))?;
        if frozen.want != want {
            return Err(FreezeError::failed(FreezeFailure::Read { want, error: FrozenError::WrongCell { found: frozen.want } }));
        }
        let count = frozen.count;
        Ok(Self { bytes, want, count })
    }

    pub(super) fn view(&self) -> FrozenHead<'_> {
        FrozenHead { bytes: &self.bytes, want: self.want, count: self.count, imports: None }
    }
}

/// The kept frozen heads of one source, by cell, in the order first asked.
struct Kept<'a> {
    cells: Covariant<'a, CapVec<OwnedHead<'a>>>,
}

impl<'a> Kept<'a> {
    fn get_or_make(&mut self, want: Want, make: impl FnOnce() -> Result<RecordBytes<'a>, FreezeError>) -> Result<FrozenHead<'_>, FreezeError> {
        let at = match self.cells.iter().position(|head| head.want == want) {
            Some(at) => at,
            None => {
                let head = OwnedHead::read(want, make()?)?;
                with alloc = self.cells.get().1 { self.cells.push(head); }
                self.cells.len() - 1
            }
        };
        self.cells.as_slice().get(at).map(OwnedHead::view).ok_or(FreezeError::Unfrozen { need: want })
    }
}

/// Heads from today's per-job [`Store`]: each cell ensured there and exported.
pub struct StoreHeads<'s, 'n, 'a, N> {
    names: N,
    keys: &'s mut Keys,
    store: &'s mut Store<'n>,
    kept: Kept<'a>,
    alloc: Alloc<'a>,
}

/// What a [`StoreHeads`] is made over.
pub struct StoreHeadsOpts<'s, 'n, 'a, N> {
    pub names: N,
    pub keys: &'s mut Keys,
    pub store: &'s mut Store<'n>,
    pub alloc: Alloc<'a>,
}

impl<'s, 'n, 'a, N: NamesSource<'n>> StoreHeads<'s, 'n, 'a, N> {
    pub fn new(o: StoreHeadsOpts<'s, 'n, 'a, N>) -> StoreHeads<'s, 'n, 'a, N> {
        StoreHeads { names: o.names, keys: o.keys, store: o.store, kept: Kept { cells: Covariant::new(CapVec::new(), o.alloc) }, alloc: o.alloc }
    }
}

impl<'n, N: NamesSource<'n>> HeadSource for StoreHeads<'_, 'n, '_, N> {
    fn frozen(&mut self, want: Want) -> Result<FrozenHead<'_>, FreezeError> {
        let (names, keys, store, alloc) = (self.names, &mut *self.keys, &mut *self.store, self.alloc);
        self.kept.get_or_make(want, || {
            store.ensure(names, keys, want).map_err(|error| FreezeError::failed(FreezeFailure::Head { want, error }))?;
            export(names, keys, store, want, Plant::None, alloc)
        })
    }

    fn open(&mut self, _want: Want) -> bool {
        false
    }
}

/// Heads each frozen alone ([`freeze`]), kept by cell.
pub struct FrozenHeads<'n, 'a, N> {
    names: N,
    sized: Option<LibKey>,
    pointers: Pointers,
    frame: &'n blaze_mem::Frame,
    scratch: Alloc<'static>,
    kept: Kept<'a>,
    alloc: Alloc<'a>,
}

/// What a [`FrozenHeads`] is made over ([`freeze`]'s inputs).
pub struct FrozenHeadsOpts<'n, 'a, N> {
    pub names: N,
    pub sized: Option<LibKey>,
    /// The program's receiver pointer types ([`freeze`]).
    pub pointers: Pointers,
    pub frame: &'n blaze_mem::Frame,
    pub scratch: Alloc<'static>,
    pub alloc: Alloc<'a>,
}

impl<'n, 'a, N: NamesSource<'n>> FrozenHeads<'n, 'a, N> {
    pub fn new(o: FrozenHeadsOpts<'n, 'a, N>) -> FrozenHeads<'n, 'a, N> {
        FrozenHeads { names: o.names, sized: o.sized, pointers: o.pointers, frame: o.frame, scratch: o.scratch, kept: Kept { cells: Covariant::new(CapVec::new(), o.alloc) }, alloc: o.alloc }
    }
}

impl<'n, N: NamesSource<'n>> HeadSource for FrozenHeads<'n, '_, N> {
    fn frozen(&mut self, want: Want) -> Result<FrozenHead<'_>, FreezeError> {
        let (names, sized, pointers, frame, scratch, alloc) = (self.names, self.sized, self.pointers, self.frame, self.scratch, self.alloc);
        self.kept.get_or_make(want, || Ok(freeze(names, sized, pointers, want, frame, scratch, alloc)?.bytes))
    }

    fn open(&mut self, _want: Want) -> bool {
        false
    }
}

/// The request outlives the worker. Only a cell frozen here needs owned storage.
enum KeptHead<'a> {
    Known(FrozenHead<'a>),
    Made(OwnedHead<'a>),
}

impl KeptHead<'_> {
    fn view(&self) -> FrozenHead<'_> {
        match self {
            Self::Known(head) => *head,
            Self::Made(head) => head.view(),
        }
    }
}

type OwnerScope<'a, N> = dyn Fn(Want) -> Result<(N, Option<LibKey>, Pointers), &'static str> + 'a;

/// Heads each frozen in a store seeded from the others ([`freeze_seeded`], this source the
/// seed's), kept by cell: freezing N items lowers each item once.
pub struct SeededHeads<'n, 'a, N> {
    names: N,
    owner_scope: Option<&'a OwnerScope<'a, N>>,
    sized: Option<LibKey>,
    pointers: Pointers,
    frame: &'n blaze_mem::Frame,
    scratch: Alloc<'static>,
    /// Each kept cell's `(want, head, reads, values, lowered_each, published)`.
    kept: Soa<(Want, KeptHead<'a>, Covariant<'a, CapVec<Want>>, Covariant<'a, CapVec<(LibKey, u128)>>, u32, bool), Alloc<'a>>,
    /// The cells being frozen now, innermost last: the driver's explicit stack ([`MOST_MAKING`]
    /// deep at most) holding `(want, parked MakingFrame, singleflight claim)` in one SoA slab.
    making: Soa<(Want, Option<ActiveFrame<'n, 'a>>, Option<(Want, u64)>), Alloc<'a>>,
    /// Singleflight claim acquired in `made` for an inner `need` right before parking on
    /// `FreezeError::Unfrozen`, transferred into `making` by `drive` (or released by
    /// `ClearScratchGuard` on error/unwind).
    pending_claim: Option<(Want, u64)>,
    /// Small LIFO pool of reusable [`MakingFrame`]s (`Box<Store>`, `Keys`, and frame vecs)
    /// reused across freezes in this source (bounded to 16 so deep dependency chains stay warm
    /// without hoarding memory).
    free_stores: Covariant<'a, CapVec<ActiveFrame<'n, 'a>>>,
    /// Reusable encoding and import buffers shared across attempts in this source.
    buffers: Option<ScratchBox<'n, 'a>>,
    /// Each cell whose freeze failed, in the order they failed: why (its own reason, its direct
    /// need, a refusal), and the cells of the heads its last attempt read (sorted by their bytes,
    /// each once, its own left out). Asked again it is refused by that, never frozen twice.
    failed: Covariant<'a, CapVec<(Want, Unmade, Covariant<'a, CapVec<Want>>)>>,
    /// The own reason of each cell that failed by itself ([`Unmade::Own`] indexes it).
    own: Covariant<'a, CapVec<Option<FreezeError>>>,
    /// The failure rule, or a test's planted bug ([`FailPlant`]).
    plant: FailPlant,
    /// Every freeze begun, made or given up for a need frozen first (`attempts - cells` were
    /// begun again).
    pub attempts: u32,
    /// What evaluates a constant a head's type holds ([`ConstSource::eval_const`]).
    consts: Option<&'a mut (dyn ConstValues<'n> + 'a)>,
    /// Anonymous need keys include module, type, expression and hygiene.
    primitives: Covariant<'a, CapMap<LibKey, u128>>,
    /// The wants all its freezes made by lowering (heads.rs `Store::lowered`), outside constant
    /// evaluation ([`Frozen::lowered`]).
    pub lowered: u32,
    /// The wants its constant evaluator made by lowering ([`Frozen::eval_lowered`]).
    pub eval_lowered: u32,
    /// The needs met of a cell up the stack ([`HeadSource::open`]), each lowered where met.
    pub reentered: u32,
    /// The frozen heads known before this source freezes a cell itself (the request's, seeds.rs
    /// `RequestHeads`): a cell it knows is copied in, never frozen again.
    known: Option<&'a (dyn KnownHeads + 'a)>,
    /// The cells copied from `known`.
    pub taken: u32,
    /// Told each cell's freeze as it begins and ends ([`SeededHeadsOpts::owners`]).
    owners: Option<&'a (dyn ReadOwners + 'a)>,
    /// Each kept cell's index in `kept`, by its bytes ([`want_bytes`]): an ask is one probe, not
    /// a walk of every cell kept so far (a job of a large member keeps tens of thousands, and
    /// each ask walked them: quadratic in the job, lane H8).
    at: Covariant<'a, CapMap<[u8; WANT_BYTES], usize>>,
    /// Each failed cell's index in `failed`, by its bytes: the lookup of `failed`, which keeps
    /// the order.
    failed_at: Covariant<'a, CapMap<[u8; WANT_BYTES], usize>>,
    alloc: Alloc<'a>,
}

/// Why a [`SeededHeads`] cell was not made, kept for every ask of it (lane HF1: a function of
/// the cell alone, whatever order its source was asked in).
#[derive(Clone, Copy, Debug)]
enum Unmade {
    /// Its OWN freeze failed: the reason at this index of `own`. Asked, it is
    /// [`FreezeFailure::Again`] naming itself.
    Own(usize),
    /// It needed this cell, its DIRECT need (the need its last attempt met first that did not
    /// freeze), which did not freeze. Asked, it is [`FreezeFailure::Again`] naming that need.
    Needs(Want),
    /// A need of it was not the asker's to freeze for an engine's lack ([`NotTheirs::OtherUnits`],
    /// [`NotTheirs::NoCell`]): asked, it is that same typed refusal ([`FreezeFailure::NotTheirs`]),
    /// never `Again`, so every body that meets it is told the refusal's own words and class
    /// (blaze-cli engine_seeds.rs). A need its knower holds as FAILED ([`NotTheirs::Failed`]) is
    /// [`Unmade::Needs`], as one failed here is.
    Refused { want: Want, why: NotTheirs },
}

impl Unmade {
    /// The error an ask of cell `want` is handed: the first ask's and every later one's.
    fn again(self, want: Want) -> FreezeError {
        match self {
            Unmade::Own(_) => FreezeError::failed(FreezeFailure::Again { want, failed: want }),
            Unmade::Needs(failed) => FreezeError::failed(FreezeFailure::Again { want, failed }),
            Unmade::Refused { want, why } => FreezeError::failed(FreezeFailure::NotTheirs { want, why }),
        }
    }
}

/// Why a cell of a [`SeededHeads`] did not freeze, as its source keeps it ([`SeededHeads::failure`]):
/// a function of the cell, its names and the heads it read, never of the order its source was
/// asked in (lane HF1; blaze-cli engine_heads_once.rs publishes it in the request's table).
#[derive(Clone, Copy, Debug)]
pub enum CellFailure<'s> {
    /// Its own freeze failed, for this typed reason.
    Own(&'s FreezeError),
    /// It needed this cell, its direct need, which did not freeze.
    Needs(Want),
    /// A need of it, `want`, was refused as not its source's to freeze ([`Known::Refused`]).
    Refused { want: Want, why: NotTheirs },
}

/// Owned form of [`CellFailure`] drained from [`SeededHeads::take_failures`] so callers can drop
/// a temporary [`SeededHeads`] (releasing its scratch frame) while retaining exact failure causes.
#[derive(Debug)]
pub enum OwnedCellFailure {
    /// Its own freeze failed, for this typed reason.
    Own(FreezeError),
    /// It needed this cell, its direct need, which did not freeze.
    Needs(Want),
    /// A need of it, `want`, was refused as not its source's to freeze ([`Known::Refused`]).
    Refused { want: Want, why: NotTheirs },
}

impl OwnedCellFailure {
    /// Borrows this owned failure as a [`CellFailure`] for existing diagnostic formatters.
    pub fn as_ref(&self) -> CellFailure<'_> {
        match self {
            OwnedCellFailure::Own(err) => CellFailure::Own(err),
            OwnedCellFailure::Needs(want) => CellFailure::Needs(*want),
            OwnedCellFailure::Refused { want, why } => CellFailure::Refused { want: *want, why: *why },
        }
    }
}

/// The failure rule of a [`SeededHeads`], or a test's planted bug (failed_once_tests.rs).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FailPlant {
    /// Each cell keeps its own failure, every ask answered by it ([`Unmade`]).
    Rule,
    /// PLANTED BUG, for tests only: the rule before lane HF1. The ask on which a freeze fails is
    /// handed the error of the cell that failed first (the top of the stack), and every cell on
    /// the stack keeps that first failed cell as its need, none its own reason: so a cell's
    /// answer and its failure depend on whether it, or a cell needing it, was asked first.
    FirstFailedNamed,
}

/// Frozen heads a [`SeededHeads`] takes before it freezes a cell itself: the request's table
/// and what other workers froze (seeds.rs `RequestSeed`). The bytes handed back are the cell's
/// frozen head as [`freeze_seeded`] would make it: a freeze is a function of its cell and the
/// names, so a known head and one made here are equal bytes.
pub trait KnownHeads {
    /// Cell `cell`'s frozen bytes (the `BZFZ` form) when known; else whether the asker may
    /// freeze it itself, or must not (a head only its owner's task freezes).
    fn known(&self, cell: Want) -> Known<'_>;

    /// Like [`KnownHeads::known`], additionally consulting rank-ordered singleflight for closed
    /// dependency heads when `caller_stack` permits a strictly rank-decreasing wait. Returns
    /// [`KnownClaim::Freeze`] with an optional claim token that MUST be released via
    /// [`KnownHeads::release_claim`] on every exit path (success, error, or panic unwind).
    fn known_or_claim(&self, cell: Want, _caller_stack: &[Want]) -> KnownClaim<'_> {
        match self.known(cell) {
            Known::Bytes(bytes) => KnownClaim::Bytes(bytes),
            Known::Freeze => KnownClaim::Freeze(None),
            Known::Refused(why) => KnownClaim::Refused(why),
        }
    }

    /// Immediately publishes a newly frozen closed dependency cell so peer workers observe it
    /// without waiting for the outermost member head task to finish. Returns `true` when the
    /// cell was published into the shared table (so batch publish skips re-publishing it);
    /// returns `false` for non-closed cells or on error (leaving batch publish to report it).
    fn publish_closed(&self, _want: Want, _bytes: &[u8], _out: ContentId) -> bool {
        false
    }

    /// Immediately publishes any newly frozen cell (closed dependency OR member head, with its
    /// read heads and constant values) so waiting singleflight peers observe the frozen head
    /// immediately before the outermost head task returns. Defaults to [`KnownHeads::publish_closed`].
    fn publish_frozen(
        &self,
        want: Want,
        bytes: &[u8],
        out: ContentId,
        _heads: &[Want],
        _consts: &[(LibKey, u128)],
    ) -> bool {
        self.publish_closed(want, bytes, out)
    }

    /// Releases a singleflight claim previously acquired through [`KnownHeads::known_or_claim`],
    /// waking waiting peer workers (safe during error or panic unwind, rule 20).
    fn release_claim(&self, _cell: Want, _token: u64) {}
}

/// What [`KnownHeads::known_or_claim`] answers of one cell before a worker freezes it.
#[derive(Clone, Copy, Debug)]
pub enum KnownClaim<'k> {
    /// Its frozen bytes (the `BZFZ` form): already cached or completed by a singleflight peer.
    Bytes(&'k [u8]),
    /// Not known: the asker freezes it; `Some(token)` carries a singleflight claim to release via
    /// [`KnownHeads::release_claim`].
    Freeze(Option<u64>),
    /// Not known, and not the asker's to freeze: refused, typed ([`FreezeFailure::NotTheirs`]).
    Refused(NotTheirs),
}

/// What [`KnownHeads::known`] answers of one cell.
#[derive(Clone, Copy, Debug)]
pub enum Known<'k> {
    /// Its frozen bytes (the `BZFZ` form).
    Bytes(&'k [u8]),
    /// Not known: the asker freezes it (a dependency's head: one unit, frozen once a machine).
    Freeze,
    /// Not known, and not the asker's to freeze: refused, typed ([`FreezeFailure::NotTheirs`]).
    Refused(NotTheirs),
}

/// Why a cell is not the asker's to freeze (blaze-cli engine_seeds.rs `StretchHeads`: a body
/// never freezes a member crate's head; it is its head task's run for the body's unit, or the
/// body is refused). `said`: the head by path and the reason, in the knower's words (rule 19).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NotTheirs {
    /// Its head task froze it under other units than the asker's only.
    OtherUnits { said: &'static str },
    /// Its head task defines no cell of it this request (not planned, no such cell, or no task
    /// covers it): which, in `said`. The engine's own inconsistency, never the project's.
    NoCell { said: &'static str },
    /// Its head task ran for the asker's unit and could not freeze it: `said` quotes that
    /// task's own reason (blaze-cli engine_head_notes.rs `Failed`). The project's head, not
    /// the engine: the asker is not checked, as a head it froze itself and could not make
    /// (blaze-cli engine_bodies.rs `unmade_head`), the head reported once, at its task. Also a
    /// cell the Heads stage's table holds as FAILED (blaze-cli engine_heads_once.rs `HeadsOnce`,
    /// lane HF1): some freeze of it this request failed, `said` its own reason's words, so no
    /// worker freezes it again; a cell that needs it fails naming it ([`CellFailure::Needs`]).
    Failed { said: &'static str },
}

impl NotTheirs {
    pub fn said(self) -> &'static str {
        match self {
            NotTheirs::OtherUnits { said } | NotTheirs::NoCell { said } | NotTheirs::Failed { said } => said,
        }
    }
}

/// What a [`SeededHeads`] is made over: [`freeze`]'s inputs and the constant evaluator.
pub struct SeededHeadsOpts<'n, 'a, N> {
    pub names: N,
    pub sized: Option<LibKey>,
    /// The program's receiver pointer types ([`freeze`]; front2 receiver.rs `Pointers::find`,
    /// found once a job by the caller, as project.rs `ProjectWorld::new` finds them once).
    pub pointers: Pointers,
    pub frame: &'n blaze_mem::Frame,
    pub scratch: Alloc<'static>,
    pub alloc: Alloc<'a>,
    /// `None`: a constant requiring full evaluation is refused ([`ConstRefused::NoEvaluator`]).
    pub consts: Option<&'a mut (dyn ConstValues<'n> + 'a)>,
    /// The heads known before a freeze ([`KnownHeads`]); `None`: every cell is frozen here. A
    /// cell taken from it keeps no reads ([`HeadCells::cell`] answers it with none), so a head
    /// task, whose read list is its source's, takes none.
    pub known: Option<&'a (dyn KnownHeads + 'a)>,
    /// Who the names reads made now belong to (front2 tables/owned_reads.rs): each attempt of
    /// a cell's freeze is entered as that cell's and left after, so a recorder with owners keeps
    /// every cell's reads apart and one source serves many head tasks. `None`: no one is told
    /// (a source a task, whose recorder is the task's).
    pub owners: Option<&'a (dyn ReadOwners + 'a)>,
}

impl<'n, 'a, N: NamesSource<'n>> SeededHeads<'n, 'a, N> {
    pub fn new(o: SeededHeadsOpts<'n, 'a, N>) -> SeededHeads<'n, 'a, N> {
        SeededHeads {
            names: o.names,
            owner_scope: None,
            sized: o.sized,
            pointers: o.pointers,
            frame: o.frame,
            scratch: o.scratch,
            kept: Soa::new_in(o.alloc),
            making: Soa::new_in(o.alloc),
            pending_claim: None,
            free_stores: Covariant::new(CapVec::new(), o.alloc),
            buffers: None,
            failed: Covariant::new(CapVec::new(), o.alloc),
            own: Covariant::new(CapVec::new(), o.alloc),
            plant: FailPlant::Rule,
            attempts: 0,
            consts: o.consts,
            primitives: Covariant::new(CapMap::new(), o.alloc),
            lowered: 0,
            eval_lowered: 0,
            reentered: 0,
            known: o.known,
            taken: 0,
            owners: o.owners,
            at: Covariant::new(CapMap::new(), o.alloc),
            failed_at: Covariant::new(CapMap::new(), o.alloc),
            alloc: o.alloc,
        }
    }

    /// Use the defining crate's tables and language items for every cell in a shared freeze.
    pub fn with_owner_scope(mut self, scope: &'a OwnerScope<'a, N>) -> Self {
        self.owner_scope = Some(scope);
        self
    }

    fn scope(&self, want: Want) -> Result<(N, Option<LibKey>, Pointers), FreezeError> {
        match self.owner_scope {
            Some(scope) => scope(want).map_err(|why| FreezeError::failed(FreezeFailure::OwnerScope { want, why })),
            None => Ok((self.names, self.sized, self.pointers)),
        }
    }

    /// Cell `want` kept at the end of `kept` (its bytes pushed there just now): indexed.
    fn index_last(&mut self, want: Want) {
        with alloc = self.alloc { self.at.insert(want_bytes(want), self.kept.len() - 1); }
    }

    /// The cells frozen so far, in the order they were finished.
    pub fn cells(&self) -> impl Iterator<Item = Want> + '_ {
        self.kept.column::<0>().iter().copied()
    }

    /// Each kept cell with the wants its freeze lowered (outside constant evaluation), in the
    /// order finished; 0 for a cell taken from the known heads.
    pub fn lowered_each(&self) -> impl Iterator<Item = (Want, u32)> + '_ {
        self.kept.column::<0>().iter().copied().zip(self.kept.column::<4>().iter().copied())
    }

    /// How many cells it keeps (frozen here or taken from its known heads).
    pub fn kept_len(&self) -> usize {
        self.kept.len()
    }

    /// How many cells' freezes failed until now (a mark for [`SeededHeads::failed_since`]).
    pub fn failed_len(&self) -> usize {
        self.failed.len()
    }

    /// The cell the last failure recorded from mark `from` on is about: one that failed by
    /// itself (the top of its stack, `drive`, recorded last of its ask), else the need it names.
    /// `None`: no freeze failed since `from`. Every failure since a mark, each with its own
    /// reason, is [`SeededHeads::failures_from`].
    pub fn failed_since(&self, from: usize) -> Option<Want> {
        self.failed.as_slice().get(from..)?.last().map(|(w, unmade, _)| match unmade {
            Unmade::Own(_) => *w,
            Unmade::Needs(need) => *need,
            Unmade::Refused { want, .. } => *want,
        })
    }

    /// Cell `failed`'s kept failure as the source answers it.
    fn failure_at(&self, at: usize) -> Option<(Want, CellFailure<'_>, &[Want])> {
        let (w, unmade, heads) = self.failed.as_slice().get(at)?;
        let failure = match unmade {
            Unmade::Own(i) => CellFailure::Own(self.own.as_slice().get(*i)?.as_ref()?),
            Unmade::Needs(need) => CellFailure::Needs(*need),
            Unmade::Refused { want, why } => CellFailure::Refused { want: *want, why: *why },
        };
        Some((*w, failure, heads.as_slice()))
    }

    /// Why cell `want` did not freeze, and the cells of the heads its last attempt read (sorted
    /// by their bytes, each once, its own left out; with its direct need for a
    /// [`CellFailure::Needs`]); `None` when it froze or was never asked. A function of the cell
    /// alone (module docs of blaze-cli engine_heads_once.rs; failed_once_tests.rs): its own
    /// reads are its source's owners' (front2 tables/owned_reads.rs), entered as it.
    pub fn failure(&self, want: Want) -> Option<(CellFailure<'_>, &[Want])> {
        let at = *self.failed_at.get().0.get(&want_bytes(want))?;
        self.failure_at(at).map(|(_, failure, heads)| (failure, heads))
    }

    /// Each cell that failed from mark `from` on ([`SeededHeads::failed_len`]), in the order
    /// recorded, with its failure and the heads it read ([`SeededHeads::failure`]): what a caller
    /// publishes after an ask (blaze-cli engine_heads_once.rs `publish_since`; seeds.rs
    /// `RequestSeed::seed` hands each own reason to the request).
    pub fn failures_from(&self, from: usize) -> impl Iterator<Item = (Want, CellFailure<'_>, &[Want])> + '_ {
        (from..self.failed.len()).filter_map(move |at| self.failure_at(at))
    }

    /// Drains all recorded failures out of this source in order, transferring ownership of each
    /// [`FreezeError`] so the caller can drop this [`SeededHeads`] and reset its scratch frame
    /// while preserving exact failure causes for later inspection.
    pub fn take_failures(&mut self, mut out: impl FnMut(Want, OwnedCellFailure)) {
        if self.failed.is_empty() {
            return;
        }
        self.failed_at.clear();
        // Detach both buffers before calling out. An unwinding visitor drops
        // the unvisited suffix and leaves the source consistently empty.
        let mut failed = core::mem::replace(&mut self.failed, Covariant::new(CapVec::new(), self.alloc));
        let mut own = core::mem::replace(&mut self.own, Covariant::new(CapVec::new(), self.alloc));
        failed.reverse();
        while let Some((w, unmade, _heads)) = failed.pop() {
            match unmade {
                Unmade::Own(i) => {
                    let err = own.get_mut_at(i).and_then(Option::take).unwrap_or_else(|| {
                        FreezeError::failed(FreezeFailure::Read { want: w, error: FrozenError::Short { what: "a failed head's reason" } })
                    });
                    out(w, OwnedCellFailure::Own(err));
                }
                Unmade::Needs(need) => out(w, OwnedCellFailure::Needs(need)),
                Unmade::Refused { want, why } => out(w, OwnedCellFailure::Refused { want, why }),
            }
        }
        own.clear();
        self.failed = failed;
        self.own = own;
    }

    /// From now on, failures follow `plant` (the failure test's planted bug, failed_once_tests.rs).
    #[cfg(test)]
    pub(crate) fn plant_failures(&mut self, plant: FailPlant) {
        self.plant = plant;
    }

    /// Each cell kept from index `from` on that this source froze itself (not one taken from
    /// its known heads and not already published early via [`KnownHeads::publish_closed`]), with
    /// its frozen bytes, in the order finished: what a caller publishes after an ask
    /// (seeds.rs `RequestSeed`).
    pub fn frozen_from(&self, from: usize) -> impl Iterator<Item = (Want, &[u8])> + '_ {
        let (wants, heads, _, _, _, published) = self.kept.columns();
        wants
            .iter()
            .zip(heads.iter())
            .zip(published.iter())
            .skip(from)
            .filter_map(|((&want, head), &published)| (!published).then(|| (want, head.view().bytes())))
    }

    /// Cell `want`'s index in `kept`, frozen on first ask ([`freeze_seeded`], this source the
    /// seed's) and kept with its reads. A failed cell is refused again by name, never frozen
    /// twice. Asked inside a freeze (`seed` -> [`HeadSource::frozen`]) for a cell not yet
    /// frozen, it answers [`FreezeError::Unfrozen`] and the driver freezes that cell first: no
    /// freeze runs inside another, so the stack is `making` and not the thread's.
    fn made(&mut self, want: Want) -> Result<usize, FreezeError> {
        let key = want_bytes(want);
        if let Some(&at) = self.at.get().0.get(&key) {
            return Ok(at);
        }
        if let Some(&at) = self.failed_at.get().0.get(&key) {
            let (_, unmade, _) = self.failed.as_slice().get(at).ok_or(FreezeError::Unfrozen { need: want })?;
            return Err(unmade.again(want));
        }
        // Known already (the request's table, another worker's freeze, or completed by a
        // singleflight peer): borrow its immutable bytes for the worker's lifetime, and
        // never frozen again. Not the asker's to freeze: refused by the knower's words.
        let mut claim: Option<(Want, u64)> = None;
        let bytes = match self.known.map(|known| known.known_or_claim(want, self.making.column::<0>())) {
            Some(KnownClaim::Bytes(bytes)) => Some(bytes),
            Some(KnownClaim::Refused(why)) => return Err(FreezeError::failed(FreezeFailure::NotTheirs { want, why })),
            Some(KnownClaim::Freeze(tok)) => {
                claim = tok.map(|t| (want, t));
                None
            }
            None => None,
        };
        if let Some(bytes) = bytes {
            let parsed = FrozenHead::read(bytes).map_err(|error| FreezeError::failed(FreezeFailure::Read { want, error }))?;
            if parsed.want != want {
                return Err(FreezeError::failed(FreezeFailure::Read { want, error: FrozenError::WrongCell { found: parsed.want } }));
            }
            self.kept.push((want, KeptHead::Known(parsed), Covariant::new(CapVec::new(), self.alloc), Covariant::new(CapVec::new(), self.alloc), 0, true));
            self.index_last(want);
            self.taken += 1;
            return Ok(self.kept.len() - 1);
        }
        if !self.making.is_empty() {
            if let (Some((prev_w, prev_tok)), Some(known)) = (self.pending_claim.take(), self.known) {
                known.release_claim(prev_w, prev_tok);
            }
            self.pending_claim = claim;
            return Err(FreezeError::Unfrozen { need: want });
        }
        // Drop every active `MakingFrame` and singleflight claim on exit (including error and
        // panic unwind paths, rule 20) so waiting peers never stall. `free_stores` stays alive
        // across `made()` calls in this `SeededHeads` batch and drops when `SeededHeads` drops
        // (avoiding repeated `Store`/`Keys` teardown and allocation between heads in one batch).
        struct ClearScratchGuard<'s, 'n, 'a, N>(&'s mut SeededHeads<'n, 'a, N>, Covariant<'a, CapVec<usize>>);
        impl<N> Drop for ClearScratchGuard<'_, '_, '_, N> {
            fn drop(&mut self) {
                // A failed or unwound drive must not serve an unfinished cycle
                // (or a later cell that imported it) on the next cache hit.
                if let Some(&first) = self.1.first() {
                    if let Some(buffers) = &mut self.0.buffers {
                        buffers.imports.owner_beginning_reads.get_mut().take();
                        buffers.imports.owner_member_reads.get_mut().take();
                    }
                    while self.0.kept.len() > first {
                        let Some((cell, ..)) = self.0.kept.pop() else { break };
                        self.0.at.remove(&want_bytes(cell));
                        if let Some(owners) = self.0.owners {
                            owners.restart(cell);
                        }
                    }
                }
                if let Some(known) = self.0.known {
                    if let Some((w, tok)) = self.0.pending_claim.take() {
                        known.release_claim(w, tok);
                    }
                    while let Some((_, frame, claim)) = self.0.making.pop() {
                        if let Some((w, tok)) = claim {
                            known.release_claim(w, tok);
                        }
                        drop(frame);
                    }
                } else {
                    self.0.pending_claim = None;
                    self.0.making.clear();
                }
            }
        }
        let provisional = Covariant::new(CapVec::new(), self.alloc);
        let mut guard = ClearScratchGuard(self, provisional);
        guard.0.making.push((want, None, claim));
        let driven = guard.0.drive(want, &mut guard.1);
        if driven.is_ok() {
            guard.1.clear();
        }
        drop(guard);
        driven?;
        // The driver returns once `want`, the stack's bottom, is kept.
        self.at.get().0.get(&key).copied().ok_or_else(|| FreezeError::Unfrozen { need: want })
    }

    /// Acquires a clean [`MakingFrame`] from `self.free_stores` or allocates a new one.
    /// A recycled store gets the new owner's language items before its first use.
    fn take_frame(&mut self, want: Want, sized: Option<LibKey>, pointers: Pointers) -> ActiveFrame<'n, 'a> {
        let mut frame = if let Some(mut reused) = self.free_stores.pop() {
            reused.store.reset(sized, pointers);
            reused.used_open_head = false;
            reused.want = want;
            reused.in_const = None;
            reused.pending_seed = None;
            reused.by_eval = 0;
            reused.last_const = want.key();
            reused
        } else {
            blaze_own::Box::new_in(MakingFrame {
                used_open_head: false,
                want,
                store: store_boxed(sized, pointers, self.frame, self.scratch),
                keys: Keys::new_in(self.scratch),
                stack: Covariant::new(CapVec::new(), self.scratch),
                const_stack: Covariant::new(CapVec::new(), self.scratch),
                in_const: None,
                pending_seed: None,
                asked: Covariant::new(CapSet::new(), self.alloc),
                by_eval: 0,
                noted: Covariant::new(CapVec::new(), self.alloc),
                last_const: want.key(),
            }, self.alloc)
        };
        with alloc = self.scratch { frame.stack.push(HeadFrame::new(want)); }
        frame
    }

    /// Pool the entire allocation, so suspending and resuming only moves its handle.
    fn recycle_frame(&mut self, mut frame: ActiveFrame<'n, 'a>) {
        if self.free_stores.len() < MAX_POOLED_STORES {
            frame.keys.clear();
            frame.stack.clear();
            frame.const_stack.clear();
            frame.asked.clear();
            frame.noted.clear();
            with alloc = self.alloc { self.free_stores.push(frame); }
        }
    }

    /// Freeze the cells on `making`, innermost first, until it is empty: a freeze that meets a
    /// need not yet frozen parks its [`MakingFrame`] (preserving its `Store`, `Keys`, lowered
    /// frames, and noted needs), pushes the need, and resumes in place once the need is kept.
    /// Rule 18: each attempt keeps a cell or pushes one, the stack at most [`MOST_MAKING`] deep,
    /// the attempts at most [`MOST_ATTEMPTS`]. A failure fails every cell on the stack (each needs
    /// the one above it), each kept with ITS OWN failure ([`Unmade`]): the top its own reason,
    /// each below it the cell above it, its direct need. The asker is answered its own cell's
    /// kept failure, as every later ask is (lane HF1).
    fn drive(&mut self, want: Want, provisional: &mut CapVec<usize>) -> Result<(), FreezeError> {
        let (scratch, alloc, owners) = (self.scratch, self.alloc, self.owners);
        for _ in 0..MOST_ATTEMPTS {
            let Some(&top) = self.making.column::<0>().last() else {
                return self.close_cycles(want, provisional);
            };
            self.attempts += 1;
            let (names, sized, pointers) = self.scope(top)?;
            // This attempt's reads are `top`'s (front2 tables/owned_reads.rs): its lookups, the
            // ones that find and seed its needs, and its constants' evaluation.
            if let Some(owners) = owners {
                owners.enter(top);
            }
            let existing = self.making.column_mut::<1>().last_mut().and_then(Option::take);
            let mut buffers = self.buffers.take().unwrap_or_else(|| blaze_own::Box::new_in(DriveScratch {
                encode: head_record::EncodeScratch::new_in(alloc),
                imports: FrozenImportCacheIn::new_in(alloc),
            }, alloc));
            let DriveScratch { encode, imports } = &mut *buffers;
            let record_owner_members = owners.is_some();
            let before = self.reentered;
            let (mut active, attempt) = match existing {
                Some(mut frame) => {
                    let res = freeze_frame_step(names, &mut frame, self, scratch, alloc, encode, imports, record_owner_members);
                    (Some(frame), res)
                }
                None => match cell_of(names, top) {
                    Ok(cell) if cell != top => (None, Err(FreezeError::failed(FreezeFailure::NotACell { want: top, cell }))),
                    Ok(_) => {
                        let mut frame = self.take_frame(top, sized, pointers);
                        let res = freeze_frame_step(names, &mut frame, self, scratch, alloc, encode, imports, record_owner_members);
                        (Some(frame), res)
                    }
                    Err(e) => (None, Err(e)),
                },
            };
            self.buffers = Some(buffers);
            if self.reentered != before {
                if let Some(frame) = &mut active {
                    frame.used_open_head = true;
                }
            }
            if let Some(owners) = owners {
                owners.leave();
            }
            match attempt {
                Ok(f) => {
                    if let (Some((w, tok)), Some(known)) = (self.pending_claim.take(), self.known) {
                        known.release_claim(w, tok);
                    }
                    let replay = owners.is_some() && active.as_ref().is_some_and(|frame| frame.used_open_head);
                    if let Some(frame) = active.take() {
                        self.recycle_frame(frame);
                    }
                    // Verify once on insert (Rule 74) and immediately publish newly frozen cells
                    // before releasing any singleflight claim so woken peers observe the published
                    // bytes on their very next lookup.
                    // Leave the claim on the guarded stack through validation and
                    // publication. ClearScratchGuard releases it on error or unwind.
                    let head = OwnedHead::read(top, f.bytes)?;
                    if replay {
                        with alloc = alloc { provisional.push(self.kept.len()); }
                    }
                    let early = provisional.is_empty() && self.known.is_some_and(|known| {
                        known.publish_frozen(top, &head.bytes, head.view().meaning(), &f.reads, &f.consts)
                    });
                    let (_, _, claim) = self.making.pop().ok_or(FreezeError::Unfrozen { need: top })?;
                    if let (Some((w, tok)), Some(known)) = (claim, self.known) {
                        known.release_claim(w, tok);
                    }
                    self.lowered += f.lowered;
                    self.eval_lowered += f.eval_lowered;
                    self.kept.push((top, KeptHead::Made(head), f.reads, f.consts, f.lowered, early));
                    self.index_last(top);
                }
                Err(FreezeError::Unfrozen { need }) => {
                    if let (Some(frame), Some(slot)) = (active.take(), self.making.column_mut::<1>().last_mut()) {
                        *slot = Some(frame);
                    }
                    let next_claim = match self.pending_claim.take() {
                        Some((w, tok)) if w == need => Some((w, tok)),
                        Some((w, tok)) => {
                            if let Some(known) = self.known {
                                known.release_claim(w, tok);
                            }
                            None
                        }
                        None => None,
                    };
                    if self.making.len() == MOST_MAKING {
                        if let (Some((w, tok)), Some(known)) = (next_claim, self.known) {
                            known.release_claim(w, tok);
                        }
                        let m = self.making.column::<0>();
                        let [outermost, .., a, b, c, d] = m else {
                            return Err(FreezeError::Unfrozen { need: top });
                        };
                        let innermost = [*a, *b, *c, *d];
                        return Err(FreezeError::failed(FreezeFailure::TooDeep { depth: m.len(), outermost: *outermost, innermost }));
                    }
                    self.making.push((need, None, next_claim));
                }
                Err(e) => {
                    if let (Some(frame), Some(slot)) = (active.take(), self.making.column_mut::<1>().last_mut()) {
                        *slot = Some(frame);
                    }
                    let mut stack = core::mem::replace(&mut self.making, Soa::new_in(alloc));
                    if let Some(known) = self.known {
                        for claim in stack.column_mut::<2>().iter_mut().rev() {
                            if let Some((w, tok)) = claim.take() {
                                known.release_claim(w, tok);
                            }
                        }
                    }
                    let mut noted = with alloc = alloc { Covariant::new(CapVec::with_capacity(stack.len()), alloc) };
                    for slot in stack.column_mut::<1>().iter_mut() {
                        match slot.take() {
                            Some(mut frame) => {
                                let needs = core::mem::replace(&mut frame.noted, Covariant::new(CapVec::new(), alloc));
                                with alloc = alloc { noted.push(needs); }
                                self.recycle_frame(frame);
                            }
                            None => with alloc = alloc { noted.push(Covariant::new(CapVec::new(), alloc)); },
                        }
                    }
                    return Err(self.fail(top, e, stack.column::<0>(), noted));
                }
            }
        }
        if self.making.is_empty() {
            return self.close_cycles(want, provisional);
        }
        Err(FreezeError::failed(FreezeFailure::Steps { want, most: MOST_ATTEMPTS }))
    }

    /// A back edge uses a local declaration while its peer is open. That
    /// declaration reads the peer's signature, whereas a completed import
    /// resolves the keys in the peer's record. Only the latter is independent
    /// of the root. Recompute exactly the owners that crossed a back edge,
    /// against the completed records, before exposing them for publication.
    fn close_cycles(&mut self, root: Want, indices: &[usize]) -> Result<(), FreezeError> {
        let Some(owners) = self.owners else { return Ok(()) };
        for &at in indices {
            let &want = self.kept.column::<0>().get(at).ok_or(FreezeError::Unfrozen { need: root })?;
            let (names, sized, pointers) = self.scope(want)?;
            owners.restart(want);
            owners.enter(want);
            let (frame, scratch, alloc) = (self.frame, self.scratch, self.alloc);
            let result = freeze_seeded(names, sized, pointers, want, self, frame, scratch, alloc);
            owners.leave();
            let complete = result?;
            let (_, head, reads, consts, lowered, _) = self.kept.get_mut(at).ok_or(FreezeError::Unfrozen { need: want })?;
            if complete.bytes.as_slice() != head.view().bytes() {
                return Err(FreezeError::failed(FreezeFailure::Read { want, error: FrozenError::CycleChanged }));
            }
            *reads = complete.reads;
            *consts = complete.consts;
            *lowered += complete.lowered;
            self.lowered += complete.lowered;
            self.eval_lowered += complete.eval_lowered;
        }
        Ok(())
    }

    /// The freeze of `top`, the innermost cell of `making` (the stack, its bottom the ask's
    /// cell; `noted` each one's last attempt's needs), failed with `e`: every cell on the stack
    /// kept failed, and the error the ask is answered.
    ///
    /// Each keeps ITS OWN failure (lane HF1), so its answer, its failure and its reads are a
    /// function of the cell, never of the order its source was asked in:
    /// - `top` failed by itself (its reason kept, [`CellFailure::Own`]), or because the need its
    ///   attempt met had not frozen: a need failed BEFORE (its seed answered `Again`) or one its
    ///   knower holds as failed ([`NotTheirs::Failed`]): [`CellFailure::Needs`] that need. Either
    ///   way it is the first need of its own demand order that did not freeze: the needs before it
    ///   froze, which is a fact of their cells, not of who asked first.
    /// - each cell below it needs the cell above it, the need its last attempt was given up for:
    ///   its first need not frozen in its own demand order, which then failed.
    /// - a need refused for an engine's lack ([`NotTheirs::OtherUnits`], [`NotTheirs::NoCell`]):
    ///   every cell on the stack keeps that refusal, as before (blaze-cli engine_seeds.rs).
    ///
    /// The heads each cell read are its last attempt's noted needs, as cells, under its own owner
    /// ([`SeededHeadsOpts::owners`]): the lookups that find a need's cell are the cell's reads, as
    /// they are in the attempt itself (`seed`), so no read is offered with no owner. A need whose
    /// cell cannot be told is no head read: the failure that met it is that `cell_of`'s, and its
    /// names reads are the cell's own.
    fn fail(&mut self, top: Want, e: FreezeError, making: &[Want], mut noted: Covariant<'a, CapVec<Covariant<'a, CapVec<Want>>>>) -> FreezeError {
        // Resolve the entire chain before recording any failures. An owner
        // refusal invalidates the request, including every dependent need.
        for (&cell, needs) in making.iter().zip(noted.iter_mut()) {
            let names = match self.scope(cell) {
                Ok((names, ..)) => names,
                Err(error) => return error,
            };
            if let Some(owners) = self.owners {
                owners.enter(cell);
            }
            needs.retain_mut(|need| match cell_of(names, *need) {
                Ok(c) => {
                    *need = c;
                    c != cell
                }
                Err(_) => false,
            });
            if let Some(owners) = self.owners {
                owners.leave();
            }
            needs.sort_unstable_by_key(|w| want_bytes(*w));
            crate::guarded::dedup_sorted(needs);
        }
        let heads_by_cell = noted.into_items();
        let (top_unmade, first) = match e.failure() {
            Some(FreezeFailure::NotTheirs { want: need, why: NotTheirs::Failed { .. } }) => (Unmade::Needs(*need), *need),
            Some(FreezeFailure::NotTheirs { want, why }) => (Unmade::Refused { want: *want, why: *why }, *want),
            Some(FreezeFailure::Again { want: need, failed }) => (Unmade::Needs(*need), *failed),
            None | Some(FreezeFailure::OwnerScope { .. } | FreezeFailure::NotACell { .. }
                | FreezeFailure::Fill { .. } | FreezeFailure::NoWant { .. } | FreezeFailure::Head { .. }
                | FreezeFailure::Const { .. } | FreezeFailure::Record { .. } | FreezeFailure::TooBig { .. }
                | FreezeFailure::Read { .. } | FreezeFailure::NoText { .. } | FreezeFailure::TooDeep { .. }
                | FreezeFailure::Steps { .. }) => (Unmade::Own(self.own.len()), top),
        };
        // PLANTED BUG (tests only): the rule before lane HF1, every cell naming the first failed.
        if self.plant == FailPlant::FirstFailedNamed {
            for (&w, heads) in making.iter().zip(heads_by_cell) {
                with alloc = self.alloc {
                    self.failed_at.insert(want_bytes(w), self.failed.len());
                    self.failed.push((w, Unmade::Needs(first), heads));
                }
            }
            return e;
        }
        let mut asked: Option<Unmade> = None;
        for (at, (&w, heads)) in making.iter().zip(heads_by_cell).enumerate() {
            let unmade = match (making.get(at + 1), top_unmade) {
                (None, _) => top_unmade,
                (Some(_), Unmade::Refused { .. }) => top_unmade,
                (Some(above), Unmade::Own(_) | Unmade::Needs(_)) => Unmade::Needs(*above),
            };
            asked.get_or_insert(unmade);
            with alloc = self.alloc {
                self.failed_at.insert(want_bytes(w), self.failed.len());
                self.failed.push((w, unmade, heads));
            }
        }
        let answer = match asked.zip(making.first()) {
            Some((unmade, &first)) => unmade.again(first),
            // No cell on the stack (the driver always has one): `top` alone.
            None => top_unmade.again(top),
        };
        if matches!(top_unmade, Unmade::Own(_)) {
            with alloc = self.alloc { self.own.push(Some(e)); }
        }
        answer
    }
}

/// The deepest chain of cells one ask of a [`SeededHeads`] freezes, each before the cell that
/// needs it.
pub const MOST_MAKING: usize = 1 << 12;
/// The most freeze attempts one ask of a [`SeededHeads`] makes: each keeps a cell (at most
/// seeds.rs `MOST_CELLS`) or pushes one onto the stack, so twice that bounds it.
pub const MOST_ATTEMPTS: usize = 2 << 20;

impl<'n, N: NamesSource<'n>> ConstSource<'n> for SeededHeads<'n, '_, N> {
    fn primitive(&mut self, ask: &crate::front2::anon::Ask) -> Option<u128> {
        if let Some(&bits) = self.primitives.get().0.get(&ask.need) {
            return Some(bits);
        }
        let bits = crate::front2::consts::primitive_bits(&ask.text, ask.ty)?;
        with alloc = self.alloc { self.primitives.insert(ask.need, bits); }
        Some(bits)
    }

    fn eval_const(&mut self, store: &mut Store<'n>, keys: &mut Keys, c: LibKey) -> Result<(), ConstRefused> {
        match self.consts.as_deref_mut() {
            Some(values) => values.eval(store, keys, c).map_err(ConstRefused::Eval),
            None => Err(ConstRefused::NoEvaluator),
        }
    }
}

/// What a [`HeadCells`] source read to make one cell: other heads' cells
/// ([`Frozen::reads`]) and constants' values ([`Frozen::consts`]).
pub struct CellReads<'s> {
    pub heads: &'s [Want],
    pub consts: &'s [(LibKey, u128)],
}

/// A [`HeadSource`] that keeps what each cell's freeze read: the source of [`head_task`].
pub trait HeadCells: HeadSource {
    /// Cell `want` frozen (made on its first ask, once) and what its making read.
    fn cell(&mut self, want: Want) -> Result<(FrozenHead<'_>, CellReads<'_>), FreezeError>;
}

impl<'n, N: NamesSource<'n>> HeadCells for SeededHeads<'n, '_, N> {
    fn cell(&mut self, want: Want) -> Result<(FrozenHead<'_>, CellReads<'_>), FreezeError> {
        let at = self.made(want)?;
        let (_, head, reads, values, _, _) = self.kept.get(at).ok_or(FreezeError::Unfrozen { need: want })?;
        Ok((head.view(), CellReads { heads: reads.as_slice(), consts: values.as_slice() }))
    }
}

impl<'n, N: NamesSource<'n>> HeadSource for SeededHeads<'n, '_, N> {
    fn frozen(&mut self, want: Want) -> Result<FrozenHead<'_>, FreezeError> {
        let at = self.made(want)?;
        self.kept.column::<1>().get(at).map(KeptHead::view).ok_or(FreezeError::Unfrozen { need: want })
    }

    fn open(&mut self, want: Want) -> bool {
        let open = self.making.column::<0>().contains(&want);
        self.reentered += u32::from(open);
        open
    }
}

pub use freeze_scratch::{FreezeReset, FreezeScratch};

mod freeze_scratch {
    use blaze_mem::Frame;
    use blaze_own::{Alloc, Erased, ExtendTop};
    use core::alloc::{AllocError, Allocator, Layout};
    use core::cell::RefCell;
    use core::ptr::{self, NonNull};
    use core::sync::atomic::{AtomicPtr, AtomicU8, AtomicUsize, Ordering::{Acquire, AcqRel, Release}};
    use std::boxed::Box;

    const FREE: u8 = 0;
    const ACTIVE: u8 = 1;
    const DETACHED: u8 = 2;
    // Each counted block occupies at least one byte in the frame. The high bit
    // hands reclamation to the last deallocator without a check-then-store race.
    const CLOSED: usize = 1 << (usize::BITS - 1);

    #[thread_local]
    static THREAD_TAG: u8 = 0;

    fn current_thread_tag() -> usize {
        ptr::addr_of!(THREAD_TAG).addr()
    }

    type Block = Result<NonNull<[u8]>, AllocError>;
    type Backing<'m> = RefCell<&'m mut Option<Frame>>;

    // The handle can outlive any batch. Only the owning thread can follow
    // backing, and the guard clears it before the stack cell goes away.
    struct ScratchSlot {
        state: AtomicU8,
        owner_tid: AtomicUsize,
        live_allocs: AtomicUsize,
        backing: AtomicPtr<()>,
        detached: AtomicPtr<Frame>,
    }

    static SCRATCH_SLOTS: [Erased<ScratchSlot>; 512] =
        [const { Erased::new(ScratchSlot::new(FREE)) }; 512];

    impl ScratchSlot {
        const fn new(state: u8) -> Self {
            Self {
                state: AtomicU8::new(state),
                owner_tid: AtomicUsize::new(0),
                live_allocs: AtomicUsize::new(0),
                backing: AtomicPtr::new(ptr::null_mut()),
                detached: AtomicPtr::new(ptr::null_mut()),
            }
        }

        fn acquire() -> &'static Erased<Self> {
            for slot in &SCRATCH_SLOTS {
                if slot.inner().state.compare_exchange(FREE, ACTIVE, AcqRel, Acquire).is_ok() {
                    return slot;
                }
            }
            Box::leak(Box::new(Erased::new(Self::new(ACTIVE))))
        }

        fn release(&self) {
            let frame = self.detached.swap(ptr::null_mut(), AcqRel);
            if !frame.is_null() {
                // SAFETY: only the closer or the last deallocator reaches
                // release, after all blocks are retired. A non-task Frame
                // is Send and returns storage through the process cache.
                unsafe { drop(Box::from_raw(frame)) };
            }
            self.live_allocs.store(0, Release);
            self.state.store(FREE, Release);
        }

        fn with_frame<T>(&self, f: impl FnOnce(&Frame) -> Result<T, AllocError>) -> Result<T, AllocError> {
            let tid = current_thread_tag();
            // A TLS address may be recycled after thread exit. An RMW
            // checks the current owner even in the presence of an old tag.
            if self.state.load(Acquire) != ACTIVE
                || self.owner_tid.compare_exchange(tid, tid, Acquire, Acquire).is_err()
            {
                return Err(AllocError);
            }
            let raw = self.backing.load(Acquire);
            if raw.is_null() {
                return Err(AllocError);
            }
            // SAFETY: the slot is published with this thread's TLS address
            // only while SlotGuard protects the cell. This thread alone can
            // detach it, and f cannot return a borrow. Reset takes the
            // exclusive borrow of the very same cell.
            let cell = unsafe { &*raw.cast::<Backing<'_>>() };
            let frame = cell.try_borrow().map_err(|_| AllocError)?;
            f(frame.as_ref().ok_or(AllocError)?)
        }

        fn empty(layout: Layout) -> Block {
            // A zero-sized allocation needs only a non-null aligned address.
            let ptr = NonNull::new(layout.align() as *mut u8).ok_or(AllocError)?;
            Ok(NonNull::slice_from_raw_parts(ptr, 0))
        }
    }

    // SAFETY: the slot has a stable address. Each successful nonempty allocation
    // pins its frame until deallocation or shrink to zero. Nonzero resizes keep
    // the same pin. A detached slot can only retire blocks in preserved storage.
    unsafe impl Allocator for ScratchSlot {
        fn allocate(&self, layout: Layout) -> Block {
            if layout.size() == 0 {
                return Self::empty(layout);
            }
            let block = self.with_frame(|frame| frame.allocate(layout))?;
            self.live_allocs.fetch_add(1, AcqRel);
            Ok(block)
        }

        // Allocator's default allocate_zeroed calls allocate, then clears the block.

        unsafe fn deallocate(&self, ptr: NonNull<u8>, layout: Layout) {
            if layout.size() == 0 {
                return;
            }
            // Reclaim the top block when possible. Otherwise the frame
            // retains the bytes and only the allocation count changes.
            let _ = self.with_frame(|frame| {
                // SAFETY: this slot cannot be reused while ptr is live.
                unsafe { frame.deallocate(ptr, layout) };
                Ok(())
            });
            if self.live_allocs.fetch_sub(1, AcqRel) == CLOSED + 1 {
                self.release();
            }
        }

        unsafe fn grow(&self, ptr: NonNull<u8>, old: Layout, new: Layout) -> Block {
            if old.size() == 0 {
                return self.allocate(new);
            }
            self.with_frame(|frame| {
                if old.align() == new.align() {
                    // SAFETY: grow supplies a live, exclusively owned block.
                    // ExtendTop returns frame provenance for the extended range,
                    // even if ptr was reborrowed for just the original bytes.
                    if let Some(block) = unsafe { frame.extend_top(ptr, old, new) }? {
                        return Ok(block);
                    }
                }
                let block = frame.allocate(new)?;
                // SAFETY: the new block is disjoint and at least as large.
                // Its pin replaces the old block's without changing the count.
                unsafe {
                    ptr::copy_nonoverlapping(ptr.as_ptr(), block.cast().as_ptr(), old.size());
                    frame.deallocate(ptr, old);
                }
                Ok(block)
            })
        }

        unsafe fn grow_zeroed(&self, ptr: NonNull<u8>, old: Layout, new: Layout) -> Block {
            // SAFETY: grow_zeroed has grow's preconditions for the same live block and layouts.
            let block = unsafe { self.grow(ptr, old, new) }?;
            // SAFETY: grow grants exclusive access to the new layout, and
            // old.size() <= new.size() puts the entire tail within that grant.
            unsafe { block.cast::<u8>().as_ptr().add(old.size()).write_bytes(0, new.size() - old.size()) };
            Ok(block)
        }

        unsafe fn shrink(&self, ptr: NonNull<u8>, old: Layout, new: Layout) -> Block {
            if new.size() == 0 {
                // SAFETY: shrink consumes the caller's live block.
                unsafe { self.deallocate(ptr, old) };
                return Self::empty(new);
            }
            // SAFETY: as for grow. Detached blocks can still shrink in place
            // provided the new alignment is satisfied.
            let result = self.with_frame(|frame| unsafe { frame.shrink(ptr, old, new) });
            if result.is_err() && ptr.as_ptr().align_offset(new.align()) == 0 {
                return Ok(NonNull::slice_from_raw_parts(ptr, new.size()));
            }
            result
        }
    }

    /// Reusable bump frame for head freezes. Escaping allocations keep their
    /// original frame until the last deallocation. Later batches start fresh.
    pub struct FreezeScratch {
        frame: Option<Frame>,
        reserve: usize,
        tag: blaze_mem::Tag,
        keep: usize,
    }

    /// Single-threaded reset handle for a dependency head freeze.
    pub struct FreezeReset<'k, 'm> {
        cell: &'k Backing<'m>,
        slot: &'static ScratchSlot,
        keep: usize,
    }

    impl FreezeReset<'_, '_> {
        /// Returns the previous refusal on reset. A live block or a
        /// conflicting borrow leaves the frame untouched.
        pub fn reset_and_trim(&self) -> Option<(usize, usize)> {
            if self.slot.live_allocs.load(Acquire) != 0 {
                return None;
            }
            let Ok(mut backing) = self.cell.try_borrow_mut() else { return None };
            let frame = backing.as_mut()?;
            let exhausted = frame.take_refusal().map(|full| (full.used, frame.reserved()));
            frame.reset();
            if frame.committed() > self.keep {
                frame.trim(self.keep);
            }
            exhausted
        }
    }

    struct SlotGuard<'k, 'm> {
        reset: FreezeReset<'k, 'm>,
    }

    impl Drop for SlotGuard<'_, '_> {
        fn drop(&mut self) {
            let slot = self.reset.slot;
            slot.backing.store(ptr::null_mut(), Release);
            slot.owner_tid.store(0, Release);
            if slot.live_allocs.load(Acquire) == 0 {
                let _ = self.reset.reset_and_trim();
                slot.release();
            } else {
                // Publish ownership before closing the counter. From CLOSED
                // onward the last deallocator may immediately destroy frame.
                if let Some(frame) = self.reset.cell.borrow_mut().take() {
                    slot.detached.store(Box::into_raw(Box::new(frame)), Release);
                }
                slot.state.store(DETACHED, Release);
                if slot.live_allocs.fetch_or(CLOSED, AcqRel) == 0 {
                    slot.release();
                }
            }
        }
    }

    impl FreezeScratch {
        pub fn new(reserve: usize, keep: usize, tag: blaze_mem::Tag) -> Result<Self, blaze_mem::MemError> {
            Ok(Self { frame: Some(Frame::with_reserve(reserve, tag)?), reserve, tag, keep })
        }

        // with_reserve constructs an empty frame without allocating. If a
        // future implementation needs memory, use the infallible allocator's
        // failure path, as for Box::new when detaching the previous frame.
        fn replacement(reserve: usize, tag: blaze_mem::Tag) -> Frame {
            Frame::with_reserve(reserve, tag).unwrap_or_else(|_| {
                std::alloc::handle_alloc_error(Layout::array::<u8>(reserve).unwrap_or(Layout::new::<Frame>()))
            })
        }

        /// Both modes use the same backing. The shared borrow lasts for
        /// the entire batch and ends before the guard attempts a reset.
        pub fn with_batch_alloc<R>(&mut self, f: impl FnOnce(Alloc<'static>, &Frame) -> R) -> R {
            let (reserve, tag) = (self.reserve, self.tag);
            self.with_resettable_alloc(|alloc, reset| loop {
                let frame = reset.cell.borrow();
                if let Some(active) = frame.as_ref() {
                    return f(alloc, active);
                }
                drop(frame);
                **reset.cell.borrow_mut() = Some(Self::replacement(reserve, tag));
            })
        }

        /// The guard detaches on both return and unwind, before cell drops.
        pub fn with_resettable_alloc<R>(&mut self, f: impl FnOnce(Alloc<'static>, &FreezeReset<'_, '_>) -> R) -> R {
            // An escaped block took the previous frame. Keep replacement
            // construction out of SlotGuard::drop, which may run on unwind.
            if self.frame.is_none() {
                self.frame = Some(Self::replacement(self.reserve, self.tag));
            }
            let cell = RefCell::new(&mut self.frame);
            let erased = ScratchSlot::acquire();
            let slot = erased.inner();
            let guard = SlotGuard {
                reset: FreezeReset { cell: &cell, slot, keep: self.keep },
            };
            slot.backing.store(ptr::addr_of!(cell).cast_mut().cast(), Release);
            slot.owner_tid.store(current_thread_tag(), Release);
            f(erased.handle(), &guard.reset)
        }
    }

    #[cfg(test)]
    mod tests {
        use super::{Acquire, Allocator, Box, FreezeScratch, Layout};

        fn scratch() -> FreezeScratch {
            crate::must_ok(FreezeScratch::new(8 << 20, 0, blaze_mem::Tag::Infer), "reserve scratch")
        }

        #[test]
        fn escaped_handle_refuses_new_allocations() {
            let alloc = scratch().with_batch_alloc(|alloc, _| alloc);
            assert!(alloc.allocate(Layout::new::<u64>()).is_err());
        }

        #[test]
        fn escaped_block_survives_reuse_and_owner_drop() {
            let mut scratch = scratch();
            let value = scratch.with_batch_alloc(|alloc, _| Box::new_in(73u64, alloc));
            scratch.with_resettable_alloc(|alloc, reset| {
                assert_eq!(crate::must_some(reset.cell.borrow().as_ref(), "replacement frame").used(), 0);
                let _ = reset.reset_and_trim();
                let other = Box::new_in(29u64, alloc);
                assert!(!core::ptr::eq(&*value, &*other));
            });
            drop(scratch);
            assert_eq!(*value, 73);
        }

        #[test]
        fn only_owner_can_allocate_but_another_thread_can_retire_a_detached_block() {
            // Alloc itself is thread-local. Exercise the Sync slot directly.
            let value = scratch().with_resettable_alloc(|_, reset| {
                let slot = reset.slot;
                std::thread::scope(|scope| {
                    scope.spawn(move || assert!(slot.allocate(Layout::new::<u64>()).is_err()));
                });
                Box::new_in(73u64, slot)
            });
            std::thread::scope(|scope| {
                scope.spawn(move || {
                    assert_eq!(*value, 73);
                    drop(value);
                });
            });
        }

        #[test]
        fn reset_waits_for_last_live_block() {
            scratch().with_resettable_alloc(|alloc, reset| {
                let value = Box::new_in(73u64, alloc);
                let used = crate::must_some(reset.cell.borrow().as_ref(), "active scratch frame").used();
                assert!(used > 0);
                assert_eq!(reset.reset_and_trim(), None);
                assert_eq!(crate::must_some(reset.cell.borrow().as_ref(), "active scratch frame").used(), used);
                let other = Box::new_in(29u64, alloc);
                assert_eq!(*value, 73);
                // Drop out of order so the bump cursor cannot rewind to zero on its own.
                drop(value);
                drop(other);
                assert!(crate::must_some(reset.cell.borrow().as_ref(), "active scratch frame").used() > 0);
                let _ = reset.reset_and_trim();
                assert_eq!(crate::must_some(reset.cell.borrow().as_ref(), "active scratch frame").used(), 0);
            });
        }

        #[test]
        fn resize_across_zero_pins_only_the_nonempty_block() {
            scratch().with_resettable_alloc(|alloc, reset| {
                let empty = Layout::new::<[u64; 0]>();
                let word = Layout::new::<u64>();
                let block = crate::must_ok(alloc.allocate(empty), "empty allocation");
                assert_eq!(reset.slot.live_allocs.load(Acquire), 0);
                // SAFETY: block is live with layout empty, and word is larger.
                let grown = crate::must_ok(unsafe { alloc.grow_zeroed(block.cast(), empty, word) }, "grow");
                assert_eq!(reset.slot.live_allocs.load(Acquire), 1);
                let used = crate::must_some(reset.cell.borrow().as_ref(), "active scratch frame").used();
                assert!(used > 0);
                assert_eq!(reset.reset_and_trim(), None);
                assert_eq!(crate::must_some(reset.cell.borrow().as_ref(), "active scratch frame").used(), used);
                // SAFETY: grown holds one aligned, zero-initialized u64.
                assert_eq!(unsafe { grown.cast::<u64>().as_ptr().read() }, 0);
                // SAFETY: grown is live with layout word, and empty is smaller.
                let shrunk = crate::must_ok(unsafe { alloc.shrink(grown.cast(), word, empty) }, "shrink");
                assert_eq!(reset.slot.live_allocs.load(Acquire), 0);
                let _ = reset.reset_and_trim();
                assert_eq!(crate::must_some(reset.cell.borrow().as_ref(), "active scratch frame").used(), 0);
                // SAFETY: the zero-sized grant is independent of the frame.
                unsafe { alloc.deallocate(shrunk.cast(), empty) };
                assert_eq!(reset.slot.live_allocs.load(Acquire), 0);
            });
        }

        #[cfg(panic = "unwind")]
        #[test]
        fn unwind_detaches_without_invalidating_escaped_storage() {
            let mut value = None;
            let mut scratch = scratch();
            let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                scratch.with_batch_alloc(|alloc, _| {
                    value = Some(Box::new_in(73u64, alloc));
                    panic!("unwind through scratch guard");
                });
            }));
            assert!(result.is_err());
            assert!(scratch.frame.is_none());
            scratch.with_batch_alloc(|_, frame| assert_eq!(frame.used(), 0));
            drop(scratch);
            let value = crate::must_some(value, "escaped block");
            assert_eq!(*value, 73);
            assert!(Box::allocator(&value).allocate(Layout::new::<u64>()).is_err());
        }
    }
}

#[cfg(test)]
#[test]
fn cached_imports_replay_each_distinct_read_once_per_owner() {
    use super::head_tests::{CORE_AT, a, cells, world_of};
    use super::owned_reads::{OwnedRecorder, OwnedRecorderOpts, Owning};
    use super::view::{Tables, TablesOpts};

    let (records, _, _) = world_of("#![no_std]
        pub struct A;
        pub struct B;
        impl A { pub fn a() {} }
        impl B { pub fn b() {} }");
    let wants = cells(records);
    let mut owners = wants.iter().copied().filter(|w| matches!(w, Want::Adt(_)));
    let reads = OwnedRecorder::new(OwnedRecorderOpts { alloc: a(), owning: Owning::Each });
    let names = Tables::new(TablesOpts { records, impls: None, lang_crates: &[CORE_AT], reads: &reads });
    let cache = FrozenImportCacheIn::new_in(a());
    let import = |owner| {
        reads.enter(owner);
        let before = reads.offered();
        for _ in 0..2 {
            for cell in wants.iter().copied().filter(|w| matches!(w, Want::Impl(_))) {
                let first = checker_of(cell.key()).0.to_be_bytes();
                assert_eq!(cache.key_beginning(names, Some(owner), first), Some(cell.key()));
                cache.with_members(names, cell, Some(owner), None, |members| assert_eq!(members.len(), 1));
            }
        }
        reads.leave();
        assert_eq!(reads.offered() - before, 4, "two prefixes and two containers, each offered once");
        let alloc = a();
        let mut kept = Covariant::new(CapVec::new(), alloc);
        crate::must_ok(reads.reads_of(owner, &mut |read| with alloc = alloc { kept.push(read); }), "owner reads");
        assert_eq!(kept.len(), 4);
        kept
    };
    let cold = import(crate::must_some(owners.next(), "first ADT"));
    let warm = import(crate::must_some(owners.next(), "second ADT"));
    assert_eq!(cold.as_slice(), warm.as_slice());
}

#[cfg(test)]
#[test]
fn cached_imports_replay_absence_and_empty_members_into_each_sink() {
    use super::head_tests::{CORE_AT, a, cells, world_of};
    use super::recorder::{Recorder, RecorderOpts, TableRead};
    use super::view::{Tables, TablesOpts};
    use blaze_scope::names_cells::NameCell;

    let (records, _, _) = world_of("#![no_std]\npub trait Empty {}");
    let owner = crate::must_some(cells(records).iter().copied().find(|w| matches!(w, Want::Members(_))), "trait").key();
    let cache = FrozenImportCacheIn::new_in(a());
    let first = [0; 16];
    for _ in 0..2 {
        let reads = Recorder::new(RecorderOpts { alloc: a() });
        let names = Tables::new(TablesOpts { records, impls: None, lang_crates: &[CORE_AT], reads: &reads });
        assert_eq!(cache.key_beginning(names, None, first), None);
        cache.with_members(names, Want::Head(owner), None, None, |members| assert!(members.is_empty()));
        let kept = crate::must_ok(reads.finish(), "import reads");
        assert_eq!(kept.len(), 3);
        assert!(kept.contains(&TableRead::Names(NameCell::Beginning { first })));
        assert!(kept.contains(&TableRead::Names(NameCell::Item { key: owner })));
        assert!(kept.contains(&TableRead::Names(NameCell::Members { owner })));
    }
}

#[cfg(test)]
#[test]
fn frozen_member_keys_are_derived_once_across_body_caches() {
    use super::head_tests::{a, cells, world_of};
    use crate::front2::keys::MEMBER_HASHES;
    use core::sync::atomic::{AtomicUsize, Ordering};

    let (records, sized, frame) = world_of("#![no_std]
        pub struct Row;
        impl Row { pub fn read() {} }");
    let cell = crate::must_some(cells(records).iter().copied().find(|w| matches!(w, Want::Impl(_))), "Row impl");
    let container = checker_of(cell.key());
    let expected = member_key_of(container, MemberKind::Fn, "read");
    let plans = FrozenImportPlans::new(blaze_own::testing::heap().shared());
    let plans = &plans;
    let hashes = AtomicUsize::new(0);
    std::thread::scope(|scope| {
        for _ in 0..4 {
            scope.spawn(|| {
                let before = MEMBER_HASHES.with(|n| n.get());
                for _ in 0..3 {
                    assert_eq!(plans.member_key(container, MemberKind::Fn, "read"), expected);
                }
                hashes.fetch_add(MEMBER_HASHES.with(|n| n.get()) - before, Ordering::Relaxed);
            });
        }
    });
    assert_eq!(hashes.load(Ordering::Relaxed), 1);
    let frozen = crate::must_ok(freeze(records, sized, Pointers::NOT_LOOKED_UP, cell, frame, a(), a()), "freeze impl");
    let head = crate::must_ok(FrozenHead::read(&frozen.bytes), "read impl").with_imports(plans);
    let before = MEMBER_HASHES.with(|n| n.get());
    for _ in 0..3 {
        let keys = Keys::new_in(a());
        let store = Store::new(sized, frame, a());
        crate::must_ok(file_frozen_cached(records, cell, head, &store, &keys, &FrozenImportCache::new(a()), a()), "import impl");
        assert_eq!(keys.origin(expected), Some(&Origin::Member { container, kind: MemberKind::Fn, name: Box::from("read") }));
    }
    // An unrelated library item can share the member's truncated checker key.
    let mut bytes = [0; 32];
    bytes[..16].copy_from_slice(&expected.0.to_be_bytes());
    let other = LibKey(ContentId(bytes));
    let keys = Keys::new_in(a());
    crate::must_ok(keys.item(other), "prefile colliding item");
    let store = Store::new(sized, frame, a());
    let result = file_frozen_cached(records, cell, head, &store, &keys, &FrozenImportCache::new(a()), a());
    assert!(matches!(result.as_ref().err().and_then(FreezeError::failure), Some(FreezeFailure::Head { error: HeadError::Key(c), .. })
        if c.key == expected && c.first() == Some(&Origin::Item(other))));
    assert_eq!(keys.origin(expected), Some(&Origin::Item(other)));
    assert_eq!(plans.builds.load(Ordering::Relaxed), 1);
    assert_eq!(MEMBER_HASHES.with(|n| n.get()), before);
}

#[cfg(test)]
#[test]
fn verified_text_hit_still_checks_the_recorded_extent() {
    let cache = FrozenImportCacheIn::new_in(super::head_tests::a());
    let text = "fn f() {}";
    let digest = ContentId::of("blaze.head-record.text.v1", text.as_bytes()).0;
    let len = crate::must_ok(u32::try_from(text.len()), "short text");
    assert!(cache.verify_text(ItemKey(1), len, None, digest, text));
    assert!(!cache.verify_text(ItemKey(1), len - 1, None, digest, text));
    assert!(!cache.verify_text(ItemKey(1), len, None, digest, "fn fX) {}"));
}

#[cfg(test)]
mod singleflight_hook_tests {
    use super::{
        ConstFail, ConstValues, ContentId, FrozenHead, FrozenImportCache, FrozenImportPlans,
        HeadCells, Index, Keys, Known, KnownClaim, KnownHeads, LibKey, NamesSource, Pointers,
        Prepares, SeededHeads, SeededHeadsOpts, Store, StoreConsts, Want, checker_of,
        file_frozen_cached, freeze,
    };

    #[test]
    fn primitive_lengths_freeze_without_an_evaluator() {
        use super::super::head_tests::{a, cells, world_of};
        let (names, sized, frame) = world_of("#![no_std]
            pub struct A(pub [u8; 32], pub [u8; 1 << 10]);
            pub struct B(pub [u8; 1 << 10]);");
        let mut source = SeededHeads::new(SeededHeadsOpts {
            names, sized, pointers: Pointers::NOT_LOOKED_UP, frame, scratch: a(), alloc: a(),
            consts: None, known: None, owners: None,
        });
        let mut count = 0;
        for want in cells(names).iter().copied().filter(|w| matches!(w, Want::Adt(_))) {
            let (_, reads) = crate::must_ok(source.cell(want), "a primitive length needs no evaluator");
            assert_eq!(reads.consts.len(), 1, "32 is already a literal in the type builder");
            assert_eq!(reads.consts[0].1, 1024);
            count += 1;
        }
        assert_eq!(count, 2);
        assert_eq!(source.primitives.get().0.len(), 1);
        assert_eq!(source.eval_lowered, 0);
    }

    #[test]
    fn primitive_widths_and_refusals() {
        use crate::front2::consts::primitive_bits;
        use blaze_typeck::{IntTy, PNode, UintTy};
        let u = PNode::Uint(UintTy::U8);
        let i = PNode::Int(IntTy::I8);
        assert_eq!(primitive_bits("((0x0_f_u8) + (0b1))", u), Some(16));
        assert_eq!(primitive_bits("!0o7", u), Some(248));
        assert_eq!(primitive_bits("-8 >> 1u32", i), Some(252));
        assert_eq!(primitive_bits("255 + 1", u), None);
        assert_eq!(primitive_bits("-128 / -1", i), None);
        assert_eq!(primitive_bits("1 << 8", u), None);
        assert_eq!(primitive_bits("2 % 0", u), None);
        assert_eq!(primitive_bits("1u16", u), None);
        assert_eq!(primitive_bits("N + 1", u), None);
        assert_eq!(primitive_bits("-128 % -1", i), None);
        assert_eq!(primitive_bits("1 << -1", i), None);
        assert_eq!(primitive_bits("0b102", u), None);
        assert_eq!(primitive_bits("1u8u8", u), None);
        assert_eq!(primitive_bits("0xff + 0", u), Some(255));
        let size = PNode::Uint(UintTy::Usize);
        assert_eq!(primitive_bits("0 >> 32", size), None);
        assert_eq!(primitive_bits("0x100000000 - 1", size), None);
        assert_eq!(primitive_bits("!0", size), None);
        assert_eq!(primitive_bits("1 << 31", size), Some(1u128 << 31));
        assert_eq!(primitive_bits("-1", PNode::Int(IntTy::Isize)), None);
        assert_eq!(primitive_bits("1 << 63", PNode::Uint(UintTy::U64)), Some(1u128 << 63));
    }

    #[test]
    fn literal_cast_checks_source_width_and_resolves_the_target() {
        use super::super::head_tests::world_of;
        use crate::front2::{anon::Ask, consts::literal_cast};
        use blaze_typeck::{PNode, UintTy};
        let (names, _, _) = world_of("#![no_std]\npub struct A;");
        let module = crate::must_some(names.root_module(0), "app root");
        let cast = |text: &str, ty| {
            let ask = crate::must_some(Ask::of(module, PNode::Uint(ty), parser::Edition::Edition2021, text), "typed expression");
            literal_cast(names, &ask)
        };
        assert_eq!(cast("-1i8 as u16", UintTy::U16), Some(65535));
        assert_eq!(cast("257u16 as u8", UintTy::U8), Some(1));
        assert_eq!(cast("256u8 as u16", UintTy::U16), None);
        assert_eq!(cast("1u8 as u16", UintTy::U8), None);
        assert_eq!(cast("1 + 2 as u8", UintTy::U8), None);
    }

    #[test]
    fn named_length_is_filed_once_and_reads_its_definition() {
        use super::super::head_tests::{CORE_AT, a, cells, world_of};
        use super::super::recorder::{Recorder, RecorderOpts, TableRead};
        use super::super::view::{Tables, TablesOpts};
        struct Counted<V> {
            inner: V,
            calls: usize,
        }
        impl<'n, V: ConstValues<'n>> ConstValues<'n> for Counted<V> {
            fn eval(&mut self, store: &mut Store<'n>, keys: &mut Keys, c: LibKey) -> Result<(), ConstFail> {
                self.calls += 1;
                self.inner.eval(store, keys, c)
            }
        }
        let (records, sized, frame) = world_of("#![no_std]
            pub const N: usize = 16;
            pub struct Pair { pub left: [u8; N], pub right: [u8; N] }");
        let wants = cells(records);
        let pair = crate::must_some(wants.iter().copied().find(|w| matches!(w, Want::Adt(_))), "Pair");
        let reads = Recorder::new(RecorderOpts { alloc: a() });
        let names = Tables::new(TablesOpts { records, impls: None, lang_crates: &[CORE_AT], reads: &reads });
        let index = Index::from_source_in(records, &[CORE_AT], a()).unwrap_or_else(|_| panic!("lang index"));
        let prepared = Prepares::new_in(frame.alloc(blaze_own::Erased::new(frame)).bump());
        let mut values = Counted { inner: StoreConsts { names, index: &index, prepared }, calls: 0 };
        let mut source = SeededHeads::new(SeededHeadsOpts {
            names: records, sized, pointers: Pointers::NOT_LOOKED_UP, frame, scratch: a(), alloc: a(),
            consts: Some(&mut values), known: None, owners: None,
        });
        let (_, first) = crate::must_ok(source.cell(pair), "freeze Pair");
        let &[(key, 16)] = first.consts else { panic!("both fields must share N") };
        let attempts = source.attempts;
        assert_eq!(crate::must_ok(source.cell(pair), "cached Pair").1.consts, &[(key, 16)]);
        assert_eq!(source.attempts, attempts);
        drop(source);
        assert_eq!(values.calls, 1);
        assert!(crate::must_ok(reads.finish(), "evaluation reads").contains(&TableRead::Text { key }));
    }

    #[test]
    fn one_frozen_plan_replays_names_in_twelve_separate_stores() {
        use super::super::head_tests::{CORE_AT, a, cells, world_of};
        use super::super::recorder::{Recorder, RecorderOpts, TableRead};
        use super::super::view::{Tables, TablesOpts};
        use blaze_scope::names_cells::NameCell;

        const APP: &str = "#![no_std]
            pub trait Bound {}
            pub struct Row<T: Bound> { pub value: T }";
        let (records, sized, frame) = world_of(APP);
        let wants = cells(records);
        let cell = crate::must_some(wants.iter().copied().find(|w| matches!(w, Want::Adt(_))), "Row");
        let bound = crate::must_some(wants.iter().copied().find(|w| matches!(w, Want::Members(_))), "Bound").key();
        let frozen = crate::must_ok(freeze(records, sized, Pointers::NOT_LOOKED_UP, cell, frame, a(), a()), "freeze Row");
        let plans = FrozenImportPlans::new(blaze_own::testing::heap().shared());
        let head = crate::must_ok(FrozenHead::read(&frozen.bytes), "read Row");
        let import = |head: FrozenHead<'_>, prefile: bool| {
            let (records, sized, frame) = world_of(APP);
            let reads = Recorder::new(RecorderOpts { alloc: a() });
            let names = Tables::new(TablesOpts { records, impls: None, lang_crates: &[CORE_AT], reads: &reads });
            let store = Store::new(sized, frame, a());
            let keys = Keys::new_in(a());
            if prefile {
                crate::must_ok(keys.item(bound), "prefile Bound");
            }
            crate::must_ok(file_frozen_cached(names, cell, head, &store, &keys, &FrozenImportCache::new(a()), a()), "import Row");
            assert!(keys.origin(checker_of(bound)).is_some());
            crate::must_ok(reads.finish(), "import reads")
        };
        let baseline = import(head, false);
        assert!(baseline.contains(&TableRead::Names(NameCell::Beginning { first: checker_of(bound).0.to_be_bytes() })));
        let shared = head.with_imports(&plans);
        let expected = baseline.as_slice();
        std::thread::scope(|scope| {
            for worker in 0..12 {
                scope.spawn(move || {
                    let reads = import(shared, worker % 2 == 1);
                    assert_eq!(reads.as_slice(), expected);
                });
            }
        });
        assert_eq!(plans.builds.load(core::sync::atomic::Ordering::Relaxed), 1);
    }

    struct DefaultKnown;

    impl KnownHeads for DefaultKnown {
        fn known(&self, _cell: Want) -> Known<'_> {
            Known::Freeze
        }
    }

    #[test]
    fn known_heads_defaults_preserve_existing_contract() {
        let k = DefaultKnown;
        let want = Want::Fn(LibKey(ContentId([7u8; 32])));
        assert!(matches!(k.known_or_claim(want, &[]), KnownClaim::Freeze(None)));
        assert!(!k.publish_closed(want, b"", ContentId([0u8; 32])));
        k.release_claim(want, 1);
    }
}
