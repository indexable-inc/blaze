//! The READ LIST of a code entry: what the BUILD of an instance read beyond its key, each
//! question with the digest of the answer it got, so an entry found by its key is used only
//! after every row is asked again and answered the same (AGENTS.md, "The design": a record is
//! valid by its key, or else by its read list checked against today's facts).
//!
//! ONE RECORDER. [`Recorded`] wraps the world the builder is handed (`blaze_build::Adts` and
//! its `LayoutFacts`): every method is forwarded to that world unchanged, and the questions
//! below are logged in a [`ReadLog`] as they are answered. blaze-build's traits are not
//! changed, and a method the wrapper did not forward would answer with the trait's default and
//! change the build, so every one is forwarded, recorded or not.
//!
//! RECORDED (kind: the question, then what the answer's digest holds):
//! - `Adt`: `LayoutFacts::adt` and `Adts::adt`, by item: the definition's kind, generics,
//!   variants (key, name, ctor, field count) and every field's name and type, the type digested
//!   by its structure (`term`), never by a table handle. A struct gaining a field moves it.
//! - `Repr`, `Discriminant` (item, variant), `ValidRange`: the rest of what a layout reads.
//! - `Normalize` (trait, name, arguments) and `OpaqueHidden` (the opaque's owner row: the fn
//!   whose head made it and its index; arguments, normalized): the type a projection or an
//!   `impl Trait` is at the instance, by structure.
//! - `Const` (item, arguments), `ConstBlock` and `Promoted` (owner, expression, arguments):
//!   the value's bytes, alignment, mutability and relocations, every allocation.
//! - `Static` (item): thread-local and mutable.
//! - `ObjectTrait` (trait): the vtable shape's own digest (`ObjectTrait::shape`).
//! - `DropImpl` (type): the `Drop` impl the type's glue calls.
//! - `DropWithImpl` (value type, context type): the contextual destructor instance.
//! - `Abi`, `Nounwind` (item) and `TrackCaller` (instance).
//!   ABI questions use scalar 0 for the calling convention, 1 for the explicit
//!   input types and 2 + slot for a default used by this caller.
//! - `Resolve` (a call's instance): the instance that runs, the impl a trait's fn is selected
//!   to. Not an `Adts` question: the walk asks the front end's `resolve` as it names a
//!   reference, and logs it through [`ReadLog::ask_resolve`].
//! - `ForeignStatic`, `ForeignFn` (item): a static's or a callee's C symbol, the walk's too
//!   ([`ReadLog::ask_foreign_static`], [`ReadLog::ask_foreign_fn`]).
//! - `FnMode`, `CVariadic`, `LegacyConstGenerics` (item): the signature attributes a call reads.
//! - `Laid` (owner, ordinal, arguments): the full lay of the coroutine one of whose functions
//!   the entry is (run/lay_states.rs `lay_one`: its state, region, niche and saved locals'
//!   table), digested ([`laid_answer`]); asked again by laying it again
//!   ([`Beyond::laid`]). What the lay read (the owner's recipe, its held types' layouts) is in
//!   that answer, so the lay keeps no rows of its own.
//! - `CoroutineState`, `CoroutineNiche` (owner, ordinal, arguments): a coroutine state's shape
//!   and its tag's niche as the build read them through `LayoutFacts`; asked again once the
//!   verifier has laid that state as the build's lay did (run/make_one.rs `verify_instance`).
//!
//! FORWARDED, NOT RECORDED: literals, patterns, string and format pieces, and caller sites of
//! a body (`int_lit`, `int_pat`, `float_pat`, `str_pat`, `float_lit`, `byte_str`, `str_lit`,
//! `format_template`, `caller_site`: the owner's text, in the key's body digest when the owner
//! is the instance's own fn); lang items and the run's settings (`lang_fn`, `fn_trait_method`,
//! `future_poll`, `async_items`, `deref_fn`, `index_fn`, `lang_adt`, `fmt_argument_new`,
//! `fmt_argument_adt`, `location_adt`, `panic`, `overflow_checks`, `type_names`); the
//! attribute `intrinsic`; instance keys (`const_fn_instance`); and the closure and coroutine
//! facts (`closure`, `coroutine`). A lang item or
//! attribute edited in a crate of the workspace (a `no_core` program's) is not caught by the
//! list; neither is a closure built in an owner's body other than the instance's own fn.
//!
//! VERIFYING: [`verify_today`] asks each row again, a question already answered this run
//! answered by [`Answers`] (a binary search), any other one front-end lookup and one digest.
//!
//! A QUESTION'S BYTES outlive the run: the kind's byte, an 8-byte scalar (a variant, a name,
//! an expression), then the item and its arguments as an instance name (symbols.rs
//! `encode_instance_into`), made after the build when the ground table is free
//! ([`ReadLog::seal`]). An answer is digested when it is given, holding no table handle.

use core::cell::{Cell, RefCell};
use core::fmt;
use core::hash::Hash;
use std::alloc::Global;

use blaze_build::data::DataRecord;
use blaze_build::layout::{ClosureFacts, IntRepr, LayoutFacts, Missing, ReprAttrs, ValidRange};
use blaze_build::coroutine_state::{LaidState, StateName};
use blaze_build::{Abi, Adts, BuildError, Instance, InstanceKey, Intrinsic, StateNiche, StateShape, StaticItem};
use blaze_hash::cap::{Map, OrderSet};
use blaze_ids::key::{Field, KeyPart, KeyWriter, PartWriter, Read, Refusal, RefusalTag, Seq, kinds};
use blaze_ids::{ContentId, Domain, Hasher};
use blaze_own::Alloc;
use blaze_own::cap::Vec as CapVec;
use blaze_typeck::{Adt, ExprId, ItemKey, LangItem, List, Mutbl, Name, PNode, PTy, PTys, PatId, PortableTys, ResolveError};

use crate::body_ids::slice_range;
use crate::code_records::{EntryView, ReadRows};
use crate::guarded::{Covariant, guard};
use crate::symbols::{SymbolError, decode_instance, encode_instance_into};

/// Every answer's digest: the question's kind ([`KIND`]) and the answer ([`VALUE`]), written by
/// `blaze_ids::key` (docs/plan/design/key-parts.md), so a refusal, "none" and a value are
/// three parts that never meet. Version 3 replaces version 2's type trees with canonical DAGs
/// and gives `OutRef` its own tag. The containing code entry also keys on
/// `ProducerId<CodeBuilder>`, which includes this source (blaze-cli build.rs,
/// `CODE_BUILDER_SOURCE`).
static ANSWER: Domain = Domain::new("blaze-ladder code entry read answer 3");
/// An answer's first field: its question's kind.
const KIND: Field = Field::new(1);
/// An answer's second field: the answer.
const VALUE: Field = Field::new(2);

/// Maximum canonical definitions in a term, also bounding its active DFS path.
pub const TERM_NODES: usize = 1 << 16;

/// Maximum child slots across distinct reachable handles, counting repeated edges.
pub const TERM_EDGES: usize = 1 << 20;

/// The most questions one build may log.
pub const READS_CAP: usize = 1 << 20;

/// What a row asked (the module doc's list). The byte is the question's first.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(u8)]
pub enum ReadKind {
    Adt = 1,
    Repr = 2,
    Discriminant = 3,
    ValidRange = 4,
    Normalize = 5,
    OpaqueHidden = 6,
    Const = 7,
    ConstBlock = 8,
    Promoted = 9,
    Static = 10,
    ObjectTrait = 11,
    DropImpl = 12,
    Abi = 13,
    Nounwind = 14,
    TrackCaller = 15,
    Resolve = 16,
    /// A static's C symbol, when an `extern` block declares it (the seam's `foreign_static`).
    ForeignStatic = 17,
    /// A callee's C symbol, when it is an `extern` block's fn (its row's `FnKind::Foreign`).
    ForeignFn = 18,
    /// A fn's C-variadic parameter (`Adts::c_variadic`).
    CVariadic = 19,
    /// A fn's `#[rustc_legacy_const_generics]` (`Adts::legacy_const_generics`).
    LegacyConstGenerics = 20,
    /// The full lay of the coroutine a part's entry was built into ([`laid_answer`]), asked
    /// again by laying it again ([`Beyond::laid`]).
    Laid = 21,
    /// A coroutine state's shape (`LayoutFacts::coroutine_state`).
    CoroutineState = 22,
    /// A coroutine state's tag niche (`LayoutFacts::coroutine_niche`).
    CoroutineNiche = 23,
    /// A generic callee's trivia-free body text & resolved signature digest
    /// (`front2::poly_canon::poly_body_text_digest`): recorded ONLY when a caller actually
    /// canonicalized a call to that callee, so edits to that callee invalidate the caller
    /// without requiring `check_one` on warm hits (Rule 21).
    PolyBodyText = 24,
    DropWithImpl = 25,
    FnMode = 26,
}

impl ReadKind {
    const fn wire_byte(self) -> u8 {
        match self {
            Self::Adt => 1,
            Self::Repr => 2,
            Self::Discriminant => 3,
            Self::ValidRange => 4,
            Self::Normalize => 5,
            Self::OpaqueHidden => 6,
            Self::Const => 7,
            Self::ConstBlock => 8,
            Self::Promoted => 9,
            Self::Static => 10,
            Self::ObjectTrait => 11,
            Self::DropImpl => 12,
            Self::Abi => 13,
            Self::Nounwind => 14,
            Self::TrackCaller => 15,
            Self::Resolve => 16,
            Self::ForeignStatic => 17,
            Self::ForeignFn => 18,
            Self::CVariadic => 19,
            Self::LegacyConstGenerics => 20,
            Self::Laid => 21,
            Self::CoroutineState => 22,
            Self::CoroutineNiche => 23,
            Self::PolyBodyText => 24,
            Self::DropWithImpl => 25,
            Self::FnMode => 26,
        }
    }

    // Dense wire order, starting at one. The round-trip test pins this inverse.
    const ALL: [ReadKind; 26] = [
        ReadKind::Adt,
        ReadKind::Repr,
        ReadKind::Discriminant,
        ReadKind::ValidRange,
        ReadKind::Normalize,
        ReadKind::OpaqueHidden,
        ReadKind::Const,
        ReadKind::ConstBlock,
        ReadKind::Promoted,
        ReadKind::Static,
        ReadKind::ObjectTrait,
        ReadKind::DropImpl,
        ReadKind::Abi,
        ReadKind::Nounwind,
        ReadKind::TrackCaller,
        ReadKind::Resolve,
        ReadKind::ForeignStatic,
        ReadKind::ForeignFn,
        ReadKind::CVariadic,
        ReadKind::LegacyConstGenerics,
        ReadKind::Laid,
        ReadKind::CoroutineState,
        ReadKind::CoroutineNiche,
        ReadKind::PolyBodyText,
        ReadKind::DropWithImpl,
        ReadKind::FnMode,
    ];

    /// The kind whose byte is `byte`.
    pub fn of(byte: u8) -> Option<ReadKind> {
        Self::ALL.get(usize::from(byte.checked_sub(1)?)).copied()
    }

    pub const fn as_str(self) -> &'static str {
        match self {
            ReadKind::Adt => "an ADT's definition",
            ReadKind::Repr => "an ADT's repr",
            ReadKind::Discriminant => "a variant's discriminant",
            ReadKind::ValidRange => "a type's valid range",
            ReadKind::Normalize => "a projection's type",
            ReadKind::OpaqueHidden => "an opaque type's hidden type",
            ReadKind::Const => "a constant's value",
            ReadKind::ConstBlock => "a const block's value",
            ReadKind::Promoted => "a promoted operand's value",
            ReadKind::Static => "a static's kind",
            ReadKind::ObjectTrait => "a vtable's shape",
            ReadKind::DropImpl => "a type's Drop impl",
            ReadKind::DropWithImpl => "a type's DropWith impl for a context",
            ReadKind::Abi => "a fn's ABI",
            ReadKind::Nounwind => "a fn's unwinding",
            ReadKind::TrackCaller => "an instance's track_caller",
            ReadKind::Resolve => "the instance a call runs",
            ReadKind::ForeignStatic => "a static's C symbol",
            ReadKind::ForeignFn => "a callee's C symbol",
            ReadKind::FnMode => "a fn's execution mode",
            ReadKind::CVariadic => "a fn's C-variadic parameter",
            ReadKind::LegacyConstGenerics => "a fn's legacy const generics",
            ReadKind::Laid => "a coroutine's full lay",
            ReadKind::CoroutineState => "a coroutine state's shape",
            ReadKind::CoroutineNiche => "a coroutine state's tag niche",
            ReadKind::PolyBodyText => "a canonicalized generic callee's body text and signature",
        }
    }
}

/// Why a read list was not made or not read.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ReadsError {
    /// A type in the answer to `kind` of `item` exceeds [`TERM_NODES`] or [`TERM_EDGES`].
    TermTooLarge { kind: ReadKind, item: ItemKey },
    /// A type handle of the answer to `kind` of `item` is past its table.
    Malformed { kind: ReadKind, item: ItemKey },
    /// One question asked twice in one build and answered two ways.
    TwoAnswers { kind: ReadKind, item: ItemKey },
    /// A question's instance name did not encode or decode.
    Symbol { kind: ReadKind, item: ItemKey, why: SymbolError },
    /// A stored question of a kind this blaze does not know (an entry of the same form names
    /// only kinds it knows: a corrupt entry).
    Kind { byte: u8 },
    /// A stored question shorter than its kind and scalar.
    Question,
    /// The ground table could not take a question's arguments.
    Full { kind: ReadKind, item: ItemKey },
    /// More than [`READS_CAP`] questions in one build.
    TooMany,
    /// A stored row of `kind`, which the verifier handed in cannot ask today (the whole-program
    /// walk's [`verify`] asks no C symbol; a callee with no row): [`verify_today`] takes the row
    /// as not holding, never as holding.
    Unanswered { kind: ReadKind },
    /// `kind` of `item` was asked before the record it reads (`unmade`: an ADT's head, an
    /// explicit discriminant's value) was made: no answer, so no read list holds it (D194). The
    /// build refused it as a need and makes it; a list sealed past it would be keyed by what
    /// was asked first.
    Unmade { kind: ReadKind, item: ItemKey, unmade: ItemKey },
}

impl fmt::Display for ReadsError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let rule = "a code entry's read list (blaze-ladder code_reads.rs)";
        match *self {
            ReadsError::TermTooLarge { kind, item } => write!(f, "{rule}: {} of item {:#x} exceeds the type limit of {TERM_NODES} canonical nodes or {TERM_EDGES} edges", kind.as_str(), item.0),
            ReadsError::Malformed { kind, item } => write!(f, "{rule}: {} of item {:#x} names a type past its table", kind.as_str(), item.0),
            ReadsError::TwoAnswers { kind, item } => write!(f, "{rule}: {} of item {:#x} was answered two ways in one build", kind.as_str(), item.0),
            ReadsError::Symbol { kind, item, why } => write!(f, "{rule}: {} of item {:#x} has no instance name: {why}", kind.as_str(), item.0),
            ReadsError::Kind { byte } => write!(f, "{rule} holds a question of kind {byte}, which this blaze does not know"),
            ReadsError::Question => write!(f, "{rule} holds a question shorter than its kind and scalar"),
            ReadsError::Full { kind, item } => write!(f, "{rule}: the ground table could not take the arguments of {} of item {:#x}", kind.as_str(), item.0),
            ReadsError::TooMany => write!(f, "{rule}: more than {READS_CAP} questions in one build"),
            ReadsError::Unanswered { kind } => write!(f, "{rule} holds a row of {}, which this walk's verifier does not ask", kind.as_str()),
            ReadsError::Unmade { kind, item, unmade } => {
                write!(f, "{rule}: {} of item {:#x} was asked before the record of item {:#x} it reads was made (D194)", kind.as_str(), item.0, unmade.0)
            }
        }
    }
}

impl std::error::Error for ReadsError {}

/// A bug the read-list tests plant, to show the oracle catches it (rule 23).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ReadPlant {
    None,
    /// The recorder logs no layout question (`Adt`, `Repr`, `Discriminant`, `ValidRange`): an
    /// entry built over a struct that later gains a field would be found and used.
    SkipsLayouts,
}

/// One question as the build asked it: its arguments still handles of the walk's ground
/// table, its answer already digested.
struct Asked {
    kind: ReadKind,
    item: ItemKey,
    extra: u64,
    args_start: u32,
    args_len: u32,
    answer: ContentId,
}

/// Flat reusable backing buffers for [`ReadLog`]: cleared without freeing capacity between
/// functions so steady-state logging makes no allocation; both in the log's allocator.
struct LogBuf<'a> {
    asked: Covariant<'a, CapVec<Asked>>,
    args: Covariant<'a, CapVec<PTy>>,
}

/// The questions one build asked ([`Recorded`]), in the order asked. `'a` is its allocator's:
/// `'static` for a log kept across builds (the record walk's, the maker's, a coroutine's
/// stashed parts), a verify's scratch for the log [`verify_today`] asks through.
pub struct ReadLog<'a> {
    buf: RefCell<LogBuf<'a>>,
    /// The first question whose answer could not be digested: the build's read list is then
    /// refused ([`ReadLog::seal`]), never made short.
    stopped: Cell<Option<ReadsError>>,
    plant: ReadPlant,
    /// The log's allocator: its buffers', and the node stack of each answer it digests
    /// ([`term`]).
    alloc: Alloc<'a>,
}

impl<'a> ReadLog<'a> {
    pub fn new(plant: ReadPlant, alloc: Alloc<'a>) -> ReadLog<'a> {
        ReadLog {
            buf: RefCell::new(LogBuf {
                asked: Covariant::new(CapVec::new(), alloc),
                args: Covariant::new(CapVec::new(), alloc),
            }),
            stopped: Cell::new(None),
            plant,
            alloc,
        }
    }

    /// Forgets every question: the log is the next build's.
    pub fn clear(&self) {
        let mut buf = self.buf.borrow_mut();
        buf.asked.clear();
        buf.args.clear();
        self.stopped.set(None);
    }

    /// The count of questions logged.
    pub fn len(&self) -> usize {
        self.buf.borrow().asked.len()
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    fn stop(&self, error: ReadsError) {
        if self.stopped.get().is_none() {
            self.stopped.set(Some(error));
        }
    }

    fn ask(&self, kind: ReadKind, item: ItemKey, extra: u64, args: &[PTy], answer: Result<ContentId, Stop>) {
        if self.plant == ReadPlant::SkipsLayouts && matches!(kind, ReadKind::Adt | ReadKind::Repr | ReadKind::Discriminant | ReadKind::ValidRange) {
            return;
        }
        let answer = match answer {
            Ok(it) => it,
            Err(Stop::TooLarge) => return self.stop(ReadsError::TermTooLarge { kind, item }),
            Err(Stop::Malformed) => return self.stop(ReadsError::Malformed { kind, item }),
            Err(Stop::Unmade(unmade)) => return self.stop(ReadsError::Unmade { kind, item, unmade }),
        };
        let mut buf = self.buf.borrow_mut();
        if buf.asked.len() >= READS_CAP {
            drop(buf);
            return self.stop(ReadsError::TooMany);
        }
        let (Ok(args_start), Ok(args_len)) = (u32::try_from(buf.args.len()), u32::try_from(args.len())) else {
            drop(buf);
            return self.stop(ReadsError::TooMany);
        };
        with alloc = self.alloc {
            buf.args.extend_from_slice(args);
            buf.asked.push(Asked { kind, item, extra, args_start, args_len, answer });
        }
    }

    /// The instance call `called` runs, as the front end's `resolve` answered it, its instance
    /// names made from `ground`. Each answer has its own digest (rule 21, [`resolve_answer`]):
    /// an instance ([`Read::Have`] of its name); "no impl holds" ([`Read::Absent`]: `NoImpl`, an
    /// answer the build acts on, the language's `Clone` shims); each other refusal by its kind
    /// ([`Read::Refused`]), never digested as "no impl"; and a question the world has no answer
    /// to yet (`Missing`) is a need ([`ReadsError::Unmade`]), no digest at all.
    pub fn ask_resolve(&self, called: Instance, resolved: Result<(ItemKey, List), ResolveError>, ground: PTys<'_>, scratch: Alloc<'_>) {
        let kind = ReadKind::Resolve;
        let args = match ground.list(called.args) {
            Ok(it) => it,
            Err(_) => return self.stop(ReadsError::Malformed { kind, item: called.item }),
        };
        let answer = match resolved {
            Ok((item, list)) => {
                let mut name = guard(CapVec::new(), scratch);
                with alloc = scratch {
                    if let Err(why) = encode_instance_into(item, list, ground, &mut name.0) {
                        return self.stop(ReadsError::Symbol { kind, item, why });
                    }
                }
                Ok(resolve_answer(Read::Have(name.0.as_slice())))
            }
            Err(ResolveError::Missing(_)) => Err(Stop::Unmade(called.item)),
            Err(ResolveError::NoImpl { .. }) => Ok(resolve_answer(Read::Absent)),
            Err(why) => Ok(resolve_answer(Read::Refused(Refused::of_resolve(&why)))),
        };
        self.ask(kind, called.item, 0, args, answer);
    }

    /// Static `item`'s C symbol as the front end answered it (`None`: no `extern` block
    /// declares it, so it has a record of its own).
    pub fn ask_foreign_static(&self, item: ItemKey, c_name: Option<&str>) {
        self.ask(ReadKind::ForeignStatic, item, 0, &[], Ok(answer(ReadKind::ForeignStatic, &c_name)));
    }

    /// Callee `item`'s C symbol as its row answered it (`None`: it is no `extern` block's fn).
    pub fn ask_foreign_fn(&self, item: ItemKey, symbol: Option<&str>) {
        self.ask(ReadKind::ForeignFn, item, 0, &[], Ok(answer(ReadKind::ForeignFn, &symbol)));
    }

    /// Coroutine `ordinal` of `owner` at `args` laid out in full as `laid` digests it
    /// ([`laid_answer`]): the coroutine a part's entry was built into ([`ReadKind::Laid`]).
    pub fn ask_laid(&self, owner: ItemKey, ordinal: u32, args: &[PTy], laid: ContentId) {
        self.ask(ReadKind::Laid, owner, u64::from(ordinal), args, Ok(laid));
    }

    /// Canonicalized generic callee `item`'s trivia-free body text & resolved signature digest
    /// (`front2::poly_canon::poly_body_text_digest`, [`ReadKind::PolyBodyText`]).
    pub fn ask_poly_body_text(&self, item: ItemKey, digest: Option<ContentId>) {
        self.ask(ReadKind::PolyBodyText, item, 0, &[], Ok(answer(ReadKind::PolyBodyText, &digest)));
    }

    /// Every question `other` logged, logged here as asked (this log's plant applies), and
    /// its stop if it stopped: a coroutine's build is logged apart (run/lay_states.rs
    /// `build_laid`, once for its three functions), and each part's make takes its rows into
    /// its own read list.
    pub fn absorb(&self, other: &ReadLog<'_>) {
        // The sealed list already includes these rows. Borrowing the same
        // buffer for reading and appending would conflict.
        if core::ptr::eq(&self.stopped, &other.stopped) {
            return;
        }
        if let Some(error) = other.stopped.get() {
            self.stop(error);
        }
        let other_buf = other.buf.borrow();
        for a in other_buf.asked.iter() {
            let Some(args) = slice_range(other_buf.args.as_slice(), (a.args_start, a.args_len)) else {
                return self.stop(ReadsError::Malformed { kind: a.kind, item: a.item });
            };
            self.ask(a.kind, a.item, a.extra, args, Ok(a.answer));
        }
    }

    /// The answer of the one question logged since the last [`ReadLog::clear`].
    fn only_answer(&self, kind: ReadKind, item: ItemKey) -> Result<ContentId, ReadsError> {
        if let Some(error) = self.stopped.get() {
            return Err(error);
        }
        let buf = self.buf.borrow();
        match buf.asked.as_slice() {
            [one] => Ok(one.answer),
            [] | [_, _, ..] => Err(ReadsError::TwoAnswers { kind, item }),
        }
    }

    /// The build's read list: each question named for good (its arguments interned in
    /// `ground` and named by `encode_instance_into`), sorted by its bytes, each once. A question
    /// asked twice with two answers is refused, as is a log that stopped.
    /// `'s` is the list's allocator's, apart from the log's own `'a`.
    pub fn seal<'s>(&self, ground: &mut PortableTys<'_>, scratch: Alloc<'s>) -> Result<ReadList<'s>, ReadsError> {
        if let Some(error) = self.stopped.get() {
            return Err(error);
        }
        let buf = self.buf.borrow();
        let mut bytes = Covariant::new(CapVec::new(), scratch);
        let mut rows = with alloc = scratch {
            guard(CapVec::with_capacity(buf.asked.len()), scratch)
        };
        for a in buf.asked.iter() {
            let args = slice_range(buf.args.as_slice(), (a.args_start, a.args_len))
                .ok_or(ReadsError::Malformed { kind: a.kind, item: a.item })?;
            let list = ground.intern_list(args).map_err(|_| ReadsError::Full { kind: a.kind, item: a.item })?;
            let question_start = bytes.len();
            with alloc = scratch {
                bytes.push(a.kind.wire_byte());
                bytes.extend_from_slice(&a.extra.to_le_bytes());
                encode_instance_into(a.item, list, ground.view(), &mut bytes)
                    .map_err(|why| ReadsError::Symbol { kind: a.kind, item: a.item, why })?;
                let q_start = u32::try_from(question_start).map_err(|_| ReadsError::TooMany)?;
                let q_len = u32::try_from(bytes.len() - question_start).map_err(|_| ReadsError::TooMany)?;
                rows.0.push((q_start, q_len, a.answer, a.kind, a.item));
            }
        }
        let question = |start, len| slice_range(bytes.as_slice(), (start, len));
        rows.0.sort_unstable_by(|x, y| question(x.0, x.1).cmp(&question(y.0, y.1)));
        let mut out = with alloc = scratch {
            Covariant::new(CapVec::with_capacity(rows.0.len()), scratch)
        };
        let mut previous: Option<(&[u8], ContentId)> = None;
        for &(q_start, q_len, answer, kind, item) in rows.0.iter() {
            let q = question(q_start, q_len).ok_or(ReadsError::Question)?;
            if let Some((_, was)) = previous.filter(|&(last, _)| last == q) {
                if was != answer {
                    return Err(ReadsError::TwoAnswers { kind, item });
                }
            } else {
                previous = Some((q, answer));
                with alloc = scratch {
                    out.push((q_start, q_len, answer));
                }
            }
        }
        Ok(ReadList { bytes, rows: out })
    }
}

/// A sealed read list: rows of (question, answer digest), sorted by question, each once.
pub struct ReadList<'a> {
    bytes: Covariant<'a, CapVec<u8>>,
    rows: Covariant<'a, CapVec<(u32, u32, ContentId)>>,
}

impl<'a> ReadList<'a> {
    /// No row: an entry made from no text (the thread-local getter and ender, a builtins
    /// shim) reads nothing beyond its key.
    pub fn empty(alloc: Alloc<'a>) -> ReadList<'a> {
        ReadList {
            bytes: Covariant::new(CapVec::new(), alloc),
            rows: Covariant::new(CapVec::new(), alloc),
        }
    }

    pub fn len(&self) -> usize {
        self.rows.len()
    }

    pub fn is_empty(&self) -> bool {
        self.rows.is_empty()
    }

    /// Each row, in order.
    pub fn rows(&self) -> impl Iterator<Item = (&[u8], ContentId)> {
        self.rows.iter().map(|&(start, len, answer)| {
            // Seal checked each immutable range. Keep a broken row visible to
            // question_head as a truncated question instead of dropping it.
            let question = slice_range(self.bytes.as_slice(), (start, len)).unwrap_or(&[]);
            (question, answer)
        })
    }
}

/// What digesting an answer stopped at.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Stop {
    TooLarge,
    Malformed,
    /// The answer reads the record of this item, which is not made yet ([`ReadsError::Unmade`]).
    Unmade(ItemKey),
}

/// A `core::hash::Hasher` that feeds every write to a [`Hasher`] as one part, every integer
/// little-endian at a fixed width (`usize` and `isize` as 8 bytes): a derived `Hash` gives
/// the same digest on every machine.
struct Fed<'h>(&'h mut Hasher);

impl core::hash::Hasher for Fed<'_> {
    /// Never asked by a derived `Hash`; the parts written are the value.
    fn finish(&self) -> u64 {
        0
    }
    fn write(&mut self, bytes: &[u8]) {
        self.0.part(bytes);
    }
    fn write_u8(&mut self, v: u8) {
        self.0.part(&[v]);
    }
    fn write_u16(&mut self, v: u16) {
        self.0.part(&v.to_le_bytes());
    }
    fn write_u32(&mut self, v: u32) {
        self.0.part(&v.to_le_bytes());
    }
    fn write_u64(&mut self, v: u64) {
        self.0.part(&v.to_le_bytes());
    }
    fn write_u128(&mut self, v: u128) {
        self.0.part(&v.to_le_bytes());
    }
    fn write_usize(&mut self, v: usize) {
        self.0.part(&blaze_own::Int::widen_to::<u64>(v).to_le_bytes());
    }
    fn write_i8(&mut self, v: i8) {
        self.0.part(&v.to_le_bytes());
    }
    fn write_i16(&mut self, v: i16) {
        self.0.part(&v.to_le_bytes());
    }
    fn write_i32(&mut self, v: i32) {
        self.0.part(&v.to_le_bytes());
    }
    fn write_i64(&mut self, v: i64) {
        self.0.part(&v.to_le_bytes());
    }
    fn write_i128(&mut self, v: i128) {
        self.0.part(&v.to_le_bytes());
    }
    fn write_isize(&mut self, v: isize) {
        self.0.part(&blaze_own::Int::widen_to::<i64>(v).to_le_bytes());
    }
}

/// Both read answers and front2/program.rs's object-trait shape use the same
/// versioned term stream, including when the outer hash is a raw [`Hasher`].
pub(crate) trait TermOut {
    /// One node's tag and scalars.
    fn node(&mut self, value: impl Hash);
}

impl TermOut for Hasher {
    fn node(&mut self, value: impl Hash) {
        value.hash(&mut Fed(self));
    }
}

impl TermOut for PartWriter<'_> {
    fn node(&mut self, value: impl Hash) {
        value.hash(&mut Parts(self));
    }
}

const TERM_DAG_V1: u8 = 255;
const TERM_END: u8 = 254;

fn term_tag(node: PNode) -> u8 {
    match node {
        PNode::Bool => 0,
        PNode::Char => 1,
        PNode::Int(_) => 2,
        PNode::Uint(_) => 3,
        PNode::Float(_) => 4,
        PNode::Str => 5,
        PNode::Never => 6,
        PNode::Tuple(_) => 7,
        PNode::Ref(..) => 8,
        PNode::Ptr(..) => 9,
        PNode::Array(..) => 10,
        PNode::Slice(_) => 11,
        PNode::Pat(..) => 12,
        PNode::Adt(..) => 13,
        PNode::FnDef(..) => 14,
        PNode::FnPtr(..) => 15,
        PNode::Closure { .. } => 16,
        PNode::Future(..) => 17,
        PNode::Coroutine { .. } => 18,
        PNode::Param(_) => 19,
        PNode::Alias { .. } => 20,
        PNode::Opaque(..) => 21,
        PNode::Infer => 22,
        PNode::Error => 23,
        PNode::ConstValue { .. } => 24,
        PNode::ConstParam(_) => 25,
        PNode::Dynamic(_) => 26,
        PNode::ExTrait(..) => 27,
        PNode::ExProj { .. } => 28,
        PNode::ExAuto(_) => 29,
        PNode::Foreign(_) => 30,
        PNode::Record(..) => 31,
        PNode::Union(_) => 32,
        PNode::OutRef(_) => 33,
    }
}

/// Each tag fixes the scalar fields and (with any list length) the number of
/// child ordinals that follow. Handles never enter either output writer.
fn term_head(out: &mut impl TermOut, node: PNode) {
    out.node(term_tag(node));
    match node {
        PNode::Bool | PNode::Char | PNode::Str | PNode::Never | PNode::Infer | PNode::Error
        | PNode::OutRef(_) | PNode::Array(..) | PNode::Slice(_) => {}
        PNode::Int(it) => out.node(it),
        PNode::Uint(it) => out.node(it),
        PNode::Float(it) => out.node(it),
        PNode::Tuple(l) | PNode::Pat(_, l) | PNode::Dynamic(l) | PNode::Union(l) => out.node(l.len),
        PNode::Ref(m, _) | PNode::Ptr(m, _) => out.node(m),
        PNode::Adt(key, l) | PNode::FnDef(key, l) | PNode::Opaque(key, l) | PNode::ExTrait(key, l) => out.node((key, l.len)),
        PNode::FnPtr(l, header) => out.node((header, l.len)),
        PNode::Closure { owner, ordinal, args } | PNode::Coroutine { owner, ordinal, args } => out.node((owner, ordinal, args.len)),
        PNode::Future(expr, ..) => out.node(expr),
        PNode::Param(i) | PNode::ConstParam(i) => out.node(i),
        PNode::Alias { trait_, name, args } | PNode::ExProj { trait_, name, args, .. } => out.node((trait_, name, args.len)),
        PNode::ConstValue { bits, .. } => out.node(bits),
        PNode::ExAuto(key) | PNode::Foreign(key) => out.node(key),
        PNode::Record(s, l) => out.node((s.0, l.len)),
    }
}

/// Declaration order from `PTys::children_of`, borrowing even a shared wide list.
#[derive(Clone, Copy)]
struct TermChildren<'a> {
    prefix: Option<PTy>,
    list: &'a [PTy],
    suffix: Option<PTy>,
}

impl<'a> TermChildren<'a> {
    fn new(types: PTys<'a>, node: PNode, remaining: &mut usize) -> Result<Self, Stop> {
        let list = |l| types.list(l).map_err(|_| Stop::Malformed);
        let (prefix, list, suffix): (_, &[PTy], _) = match node {
            PNode::Tuple(l) | PNode::Record(_, l) | PNode::Union(l) | PNode::Adt(_, l) | PNode::FnDef(_, l) | PNode::FnPtr(l, _)
            | PNode::Opaque(_, l) | PNode::Closure { args: l, .. } | PNode::Coroutine { args: l, .. }
            | PNode::Alias { args: l, .. } | PNode::Dynamic(l) | PNode::ExTrait(_, l) => (None, list(l)?, None),
            PNode::Ref(_, t) | PNode::OutRef(t) | PNode::Ptr(_, t) | PNode::Slice(t) | PNode::ConstValue { ty: t, .. } => (Some(t), &[], None),
            PNode::Future(_, a, b) | PNode::Array(a, b) => (Some(a), &[], Some(b)),
            PNode::Pat(base, ranges) => (Some(base), list(ranges)?, None),
            PNode::ExProj { args, term, .. } => (None, list(args)?, Some(term)),
            PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_) | PNode::Str
            | PNode::Never | PNode::Param(_) | PNode::ConstParam(_) | PNode::Infer | PNode::Error | PNode::ExAuto(_)
            | PNode::Foreign(_) => (None, &[], None),
        };
        let arity = list.len() + usize::from(prefix.is_some()) + usize::from(suffix.is_some());
        *remaining = remaining.checked_sub(arity).ok_or(Stop::TooLarge)?;
        Ok(Self { prefix, list, suffix })
    }

    fn get(self, i: usize) -> Option<PTy> {
        let Some(slot) = i.checked_sub(usize::from(self.prefix.is_some())) else { return self.prefix };
        if slot == self.list.len() { self.suffix } else { self.list.get(slot).copied() }
    }
}

/// Write each distinct structure once, in first DFS completion order. A definition's
/// ordinal is its position, and the last definition is the root. Even in a flat table
/// with duplicate nodes, a repeated subtree can only revisit definitions already
/// emitted by its first occurrence. Thus neither sharing nor table order affects the
/// stream. The end byte separates adjacent terms in both writers.
pub(crate) fn term(out: &mut impl TermOut, t: PTy, types: PTys<'_>, scratch: Alloc<'_>) -> Result<(), Stop> {
    let root = types.node(t).map_err(|_| Stop::Malformed)?;
    let mut remaining = TERM_EDGES;
    let children = TermChildren::new(types, root, &mut remaining)?;
    out.node(TERM_DAG_V1);
    if remaining == TERM_EDGES {
        term_head(out, root);
    } else {
        with alloc = scratch {
            term_nodes(out, t, types, children, remaining)?;
        }
    }
    out.node(TERM_END);
    Ok(())
}

fn term_nodes<'a>(out: &mut impl TermOut, root: PTy, types: PTys<'a>, children: TermChildren<'a>, mut remaining: usize) -> Result<(), Stop> using alloc: Alloc<'_> {
    // Charge each handle's entire arity before descent. Every non-root handle,
    // child ordinal and sequence insertion consumes an already charged edge.
    let mut frames = guard(CapVec::new(), alloc);
    let mut ordinals = guard(CapVec::<u32>::new(), alloc);
    let mut seen = guard(Map::<PTy, Option<u32>>::new(), alloc);
    let mut sequences = guard(OrderSet::new(), alloc);
    let mut definitions = guard(OrderSet::new(), alloc);
    seen.0.insert(root, None);
    frames.0.push((root, children, 0usize));
    while let Some(&(t, children, first_id)) = frames.0.last() {
        let child_ids = ordinals.0.as_slice().get(first_id..).ok_or(Stop::Malformed)?;
        if let Some(child) = children.get(child_ids.len()) {
            match seen.0.get(&child).copied() {
                Some(Some(id)) => ordinals.0.push(id),
                Some(None) => return Err(Stop::Malformed), // edge to an active ancestor
                None => {
                    // A proper subtree of a finite term differs from every ancestor.
                    if frames.0.len() >= TERM_NODES {
                        return Err(Stop::TooLarge);
                    }
                    let node = types.node(child).map_err(|_| Stop::Malformed)?;
                    let children = TermChildren::new(types, node, &mut remaining)?;
                    seen.0.insert(child, None);
                    frames.0.push((child, children, ordinals.0.len()));
                }
            }
            continue;
        }

        // Intern exact (prefix, child) pairs so even rehashing a wide list uses
        // fixed-size keys. Zero denotes the empty sequence. Only the definition
        // ordinals, never these internal sequence numbers, reach the stream.
        let mut sequence = 0usize;
        for &id in child_ids {
            sequence = sequences.0.insert_full((sequence, id)).0 + 1;
        }
        let shape = blaze_typeck::node_shape(types.node(t).map_err(|_| Stop::Malformed)?);
        let (index, fresh) = definitions.0.insert_full((shape, sequence));
        let id = u32::try_from(index).map_err(|_| Stop::TooLarge)?;
        if fresh {
            if index >= TERM_NODES {
                return Err(Stop::TooLarge);
            }
            term_head(out, shape);
            for &child in child_ids {
                out.node(child);
            }
        }
        seen.0.insert(t, Some(id));
        let _ = frames.0.pop();
        ordinals.0.truncate(first_id);
        ordinals.0.push(id);
    }
    Ok(())
}

/// A `core::hash::Hasher` that writes each write of a derived `Hash` as one typed part
/// (`usize` widened to `u64`, `isize` to `i64`): the bridge for the front end's scalars
/// ([`ByHash`]) until blaze-typeck and blaze-build implement `KeyPart` for them.
struct Parts<'a, 'w>(&'a mut PartWriter<'w>);

impl core::hash::Hasher for Parts<'_, '_> {
    /// Never asked by a derived `Hash`; the parts written are the value.
    fn finish(&self) -> u64 {
        0
    }
    fn write(&mut self, bytes: &[u8]) {
        self.0.part(bytes);
    }
    fn write_u8(&mut self, v: u8) {
        self.0.part(&v);
    }
    fn write_u16(&mut self, v: u16) {
        self.0.part(&v);
    }
    fn write_u32(&mut self, v: u32) {
        self.0.part(&v);
    }
    fn write_u64(&mut self, v: u64) {
        self.0.part(&v);
    }
    fn write_u128(&mut self, v: u128) {
        self.0.part(&v);
    }
    fn write_usize(&mut self, v: usize) {
        self.0.part(&blaze_own::Int::widen_to::<u64>(v));
    }
    fn write_i8(&mut self, v: i8) {
        self.0.part(&v);
    }
    fn write_i16(&mut self, v: i16) {
        self.0.part(&v);
    }
    fn write_i32(&mut self, v: i32) {
        self.0.part(&v);
    }
    fn write_i64(&mut self, v: i64) {
        self.0.part(&v);
    }
    fn write_i128(&mut self, v: i128) {
        self.0.part(&v);
    }
    fn write_isize(&mut self, v: isize) {
        self.0.part(&blaze_own::Int::widen_to::<i64>(v));
    }
}

/// A front-end scalar of a fixed type by its derived `Hash` ([`Parts`]): `CtorKind`,
/// `AdtKind`, `IntTy`, `UintTy`, a relocation's `DataTarget`, a saved local's `Identity`. Each
/// is integers and ids all the way down (no address, no length of the machine's width that is
/// not widened), so its parts are the same on every machine. Private to this file.
struct ByHash<T>(T);

impl<T: Hash> KeyPart for ByHash<T> {
    fn put(&self, w: &mut PartWriter<'_>) {
        self.0.hash(&mut Parts(w));
    }
}

/// A front end's item key under its kind.
struct Item(ItemKey);

impl KeyPart for Item {
    fn put(&self, w: &mut PartWriter<'_>) {
        w.kinded(kinds::TYPECK_ITEM, &self.0.0);
    }
}

/// A front end's interned name under its kind.
struct NameOf(Name);

impl KeyPart for NameOf {
    fn put(&self, w: &mut PartWriter<'_>) {
        w.kinded(kinds::TYPECK_NAME, &self.0.0);
    }
}

impl KeyPart for ReadKind {
    fn put(&self, w: &mut PartWriter<'_>) {
        w.part(&self.wire_byte());
    }
}

/// An enum's tag type: variant 0 signed, 1 unsigned.
struct IntReprPart(IntRepr);

impl KeyPart for IntReprPart {
    fn put(&self, w: &mut PartWriter<'_>) {
        match self.0 {
            IntRepr::Signed(t) => w.variant(0, &ByHash(t)),
            IntRepr::Unsigned(t) => w.variant(1, &ByHash(t)),
        };
    }
}

/// Why the world refused a question today: each its own tag in a [`Read::Refused`], apart from
/// every value and from [`Read::Absent`] (rule 21: a refusal digested as "none" verified
/// against a row that read "none").
#[derive(Clone, Copy, PartialEq, Eq)]
enum Refused {
    /// `ResolveError::NoImpl` inside a `BuildError` (a `Resolve` question's own `NoImpl` is an
    /// answer, [`Read::Absent`]).
    NoImpl,
    Overlap,
    NotGround,
    Check,
    /// `ResolveError::Missing` inside a `BuildError` where the recorder does not make it a need
    /// (`normalize`, `opaque_hidden`, `drop_impl`): its own tag, never another refusal's.
    Missing,
    /// Any other `BuildError`.
    Build,
}

impl Refusal for Refused {
    const ALL: &'static [Refused] = &[Refused::NoImpl, Refused::Overlap, Refused::NotGround, Refused::Check, Refused::Missing, Refused::Build];

    fn tag(self) -> RefusalTag {
        RefusalTag::new(match self {
            Refused::NoImpl => 1,
            Refused::Overlap => 2,
            Refused::NotGround => 3,
            Refused::Check => 4,
            Refused::Missing => 5,
            Refused::Build => 6,
        })
    }
}

impl Refused {
    fn of_resolve(why: &ResolveError) -> Refused {
        match why {
            ResolveError::Missing(_) => Refused::Missing,
            ResolveError::NoImpl { .. } => Refused::NoImpl,
            ResolveError::Overlap { .. } => Refused::Overlap,
            ResolveError::NotGround { .. } => Refused::NotGround,
            ResolveError::Check(_) => Refused::Check,
        }
    }

    fn of_build(why: &BuildError) -> Refused {
        if let BuildError::Select(why) = why {
            Refused::of_resolve(why)
        } else {
            Refused::Build
        }
    }
}

/// The answer `value` to a `kind` question.
fn answer(kind: ReadKind, value: &(impl KeyPart + ?Sized)) -> ContentId {
    KeyWriter::new(&ANSWER).field(KIND, &kind).field(VALUE, value).finish()
}

/// The answer to a `kind` question that `fill` writes as one value, stopped where it stops (a
/// type past its table or over [`TERM_NODES`] or [`TERM_EDGES`]).
fn answer_with(kind: ReadKind, fill: impl FnOnce(&mut PartWriter<'_>) -> Result<(), Stop>) -> Result<ContentId, Stop> {
    let mut key = KeyWriter::new(&ANSWER);
    key.field(KIND, &kind).field_with(VALUE, fill)?;
    Ok(key.finish())
}

/// An `Adt` answer: none, or the ADT's shape, each field's type by its structure ([`term`],
/// its node stack in `scratch`).
fn adt_answer(adt: Option<Adt<'_>>, scratch: Alloc<'_>) -> Result<ContentId, Stop> {
    answer_with(ReadKind::Adt, |w| {
        let Some(adt) = adt else {
            w.part(&None::<()>);
            return Ok(());
        };
        w.some_with(|w| {
            w.part(&(ByHash(adt.kind), adt.generics));
            w.seq_with(adt.variants, |w, v| {
                w.part(&(Item(v.key), NameOf(v.name), ByHash(v.ctor), v.fields.len));
                w.part(&v.is_cold);
                Ok::<(), Stop>(())
            })?;
            w.seq_with(adt.fields, |w, field| {
                w.part(&NameOf(field.name));
                term(w, field.ty, adt.types, scratch)
            })?;
            Ok::<(), Stop>(())
        })?;
        Ok(())
    })
}

fn repr_answer(r: ReprAttrs) -> ContentId {
    answer(
        ReadKind::Repr,
        &((r.c, r.int.map(IntReprPart), r.transparent, r.packed, r.align), (r.simd, r.hide_niche, r.soa, r.wire_version)),
    )
}

/// A type answer of `kind` (`Normalize`, `OpaqueHidden`): the type by its structure, or the
/// refusal by its kind; the type's node stack in `scratch`.
fn ty_answer(kind: ReadKind, answer: &Result<PTy, BuildError>, ground: PTys<'_>, scratch: Alloc<'_>) -> Result<ContentId, Stop> {
    ty_answer_ref(kind, answer.as_ref().copied(), ground, scratch)
}

fn ty_answer_ref(kind: ReadKind, answer: Result<PTy, &BuildError>, ground: PTys<'_>, scratch: Alloc<'_>) -> Result<ContentId, Stop> {
    answer_with(kind, |w| match answer {
        Ok(t) => {
            w.have_with(|w| term(w, t, ground, scratch))?;
            Ok(())
        }
        Err(why) => {
            w.part(&Read::<(), Refused>::Refused(Refused::of_build(why)));
            Ok(())
        }
    })
}

/// A constant's value of `kind` (`Const`, `ConstBlock`, `Promoted`): every allocation's bytes,
/// alignment, mutability and relocations.
fn data_answer(kind: ReadKind, value: Option<&DataRecord<Global>>) -> ContentId {
    let mut key = KeyWriter::new(&ANSWER);
    key.field(KIND, &kind);
    // No part of a value stops (only a type's walk does, and a value holds none): `Never`.
    let filled = key.field_with(VALUE, |w| {
        let Some(record) = value else {
            w.part(&None::<()>);
            return Ok::<(), Never>(());
        };
        w.some_with(|w| {
            w.seq_with(record.allocs.as_slice(), |w, alloc| {
                w.part(&(alloc.bytes.as_slice(), alloc.align, alloc.mutable));
                w.seq_with(alloc.relocs.as_slice(), |w, reloc| {
                    w.part(&(reloc.offset, ByHash(reloc.target)));
                    Ok::<(), Never>(())
                })?;
                Ok::<(), Never>(())
            })?;
            Ok::<(), Never>(())
        })?;
        Ok::<(), Never>(())
    });
    finished(filled)
}

/// A key none of whose parts can stop.
type Never = core::convert::Infallible;

fn finished(filled: Result<&mut KeyWriter, Never>) -> ContentId {
    match filled {
        Ok(key) => key.finish(),
        Err(never) => match never {},
    }
}

/// A coroutine's full lay as one answer ([`ReadKind::Laid`]): its state's shape, the region
/// its flow's saved locals take, its tag's niche, and each saved local's identity, offset,
/// size and drop flag (sorted by identity: run/lay_states.rs `lay_one`). What a part's code
/// was built into, so two lays equal here build equal parts.
pub fn laid_answer(laid: &LaidState, names: &[StateName]) -> ContentId {
    let mut key = KeyWriter::new(&ANSWER);
    key.field(KIND, &ReadKind::Laid);
    let filled = key.field_with(VALUE, |w| {
        w.part(&(shape_parts(laid.shape), (laid.region.start, laid.region.end, laid.region.align), niche_parts(laid.niche)));
        w.seq_with(names, |w, n| {
            w.part(&(ByHash(n.identity), n.offset, n.size, n.flag, n.rest));
            Ok::<(), Never>(())
        })?;
        Ok::<(), Never>(())
    });
    finished(filled)
}

fn shape_parts(s: StateShape) -> (u32, u8, u32, u16) {
    (s.size, s.align, s.tag_offset, s.tag_ty.0)
}

fn niche_parts(n: StateNiche) -> (u32, u16, u32) {
    (n.tag_offset, n.tag_ty.0, n.valid_end)
}

/// `LayoutFacts::coroutine_state`'s answer ([`ReadKind::CoroutineState`]).
/// A state not laid yet is no answer: a need ([`Stop::Unmade`]), never a digest.
fn state_answer(answer: Result<Option<StateShape>, Missing>) -> Result<ContentId, Stop> {
    match answer {
        Ok(shape) => Ok(self::answer(ReadKind::CoroutineState, &shape.map(shape_parts))),
        Err(missing) => Err(Stop::Unmade(missing.item)),
    }
}

/// `LayoutFacts::coroutine_niche`'s answer ([`ReadKind::CoroutineNiche`]), as [`state_answer`].
fn niche_answer(answer: Result<Option<StateNiche>, Missing>) -> Result<ContentId, Stop> {
    match answer {
        Ok(niche) => Ok(self::answer(ReadKind::CoroutineNiche, &niche.map(niche_parts))),
        Err(missing) => Err(Stop::Unmade(missing.item)),
    }
}

/// A `Resolve` answer ([`ReadLog::ask_resolve`]): the instance's name, "no impl holds", or the
/// refusal by its kind.
fn resolve_answer(read: Read<&[u8], Refused>) -> ContentId {
    answer(ReadKind::Resolve, &read)
}

/// A `TrackCaller` answer (`Adts::track_caller`): the attribute's value, "the world does not
/// say" ([`Read::Absent`]), or the refusal by its kind, never `None`'s digest (28ea1c9b2e); a
/// `Missing` is a need of `item`, no digest.
fn track_caller_answer(answer: &Result<Option<bool>, BuildError>, item: ItemKey) -> Result<ContentId, Stop> {
    let read: Read<bool, Refused> = match answer {
        Ok(Some(value)) => Read::Have(*value),
        Ok(None) => Read::Absent,
        Err(BuildError::Select(ResolveError::Missing(_))) => return Err(Stop::Unmade(item)),
        Err(why) => Read::Refused(Refused::of_build(why)),
    };
    Ok(self::answer(ReadKind::TrackCaller, &read))
}

/// A `DropImpl` answer (`Adts::drop_impl`): the impl, none, or the refusal by its kind.
fn drop_answer(answer: &Result<Option<ItemKey>, BuildError>) -> ContentId {
    let read: Read<Item, Refused> = match answer {
        Ok(Some(item)) => Read::Have(Item(*item)),
        Ok(None) => Read::Absent,
        Err(why) => Read::Refused(Refused::of_build(why)),
    };
    self::answer(ReadKind::DropImpl, &read)
}

/// An `Abi` answer: none, or the ABI's own number.
fn abi_answer(answer: Option<Abi>) -> ContentId {
    let abi = answer.map(Abi::to_byte);
    self::answer(ReadKind::Abi, &abi)
}

/// A `Static` answer: none, or the static's kind.
fn static_answer(answer: Option<StaticItem>) -> ContentId {
    self::answer(ReadKind::Static, &answer.map(|s| (s.thread_local, s.mutable, s.extern_weak)))
}

/// The world handed to the builder, recorded ([`ReadLog`]; the module doc says which methods
/// are). `'a` is the log's allocator's ([`ReadLog`]).
pub struct Recorded<'w, 'a> {
    world: &'w dyn Adts,
    log: &'w ReadLog<'a>,
}

impl<'w, 'a> Recorded<'w, 'a> {
    pub fn new(world: &'w dyn Adts, log: &'w ReadLog<'a>) -> Recorded<'w, 'a> {
        Recorded { world, log }
    }

    fn fn_mode(&self, item: ItemKey) -> blaze_typeck::FnMode {
        let mode = self.world.fn_sig_meta(item).fn_mode;
        self.log.ask(ReadKind::FnMode, item, 0, &[], Ok(answer(ReadKind::FnMode, &crate::front2::head_record::fn_mode_byte(mode))));
        mode
    }
}

impl LayoutFacts for Recorded<'_, '_> {
    fn adt(&self, key: ItemKey) -> Option<Adt<'_>> {
        let answer = self.world.facts().adt(key);
        self.log.ask(ReadKind::Adt, key, 0, &[], adt_answer(answer, self.log.alloc));
        answer
    }

    /// A `Missing` is no answer: the log stops ([`ReadsError::Unmade`]), so the list is never
    /// sealed with it, and the build's refusal makes the record (D194).
    fn repr(&self, key: ItemKey) -> Result<ReprAttrs, Missing> {
        let answer = self.world.facts().repr(key);
        self.log.ask(ReadKind::Repr, key, 0, &[], answer.map(repr_answer).map_err(|m| Stop::Unmade(m.item)));
        answer
    }

    /// A `Missing` as [`Self::repr`]'s: never digested as an answer.
    fn discriminant(&self, key: ItemKey, variant: u32) -> Result<Option<i128>, Missing> {
        let answer = self.world.facts().discriminant(key, variant);
        let digest = match answer {
            Ok(value) => Ok(self::answer(ReadKind::Discriminant, &value)),
            Err(missing) => Err(Stop::Unmade(missing.item)),
        };
        self.log.ask(ReadKind::Discriminant, key, u64::from(variant), &[], digest);
        answer
    }

    /// A `Missing` as [`Self::repr`]'s.
    fn valid_range(&self, key: ItemKey) -> Result<ValidRange, Missing> {
        let answer = self.world.facts().valid_range(key);
        self.log.ask(ReadKind::ValidRange, key, 0, &[], answer.map(|r| self::answer(ReadKind::ValidRange, &(r.start, r.end))).map_err(|m| Stop::Unmade(m.item)));
        answer
    }

    fn normalize(&self, trait_: ItemKey, name: Name, args: &[PTy], ground: &mut PortableTys<'_>) -> Result<blaze_build::NormStep, BuildError> {
        let answer = self.world.facts().normalize(trait_, name, args, ground);
        // Concrete recorded builds only emit `NormStep::Reduced`; digesting `step.ty()` preserves
        // read-list compatibility with existing store certificates.
        self.log.ask(
            ReadKind::Normalize,
            trait_,
            name.0,
            args,
            ty_answer_ref(ReadKind::Normalize, answer.as_ref().map(|step| step.ty()), ground.view(), self.log.alloc),
        );
        answer
    }

    fn closure(&self, owner: ItemKey, ordinal: u32) -> Option<ClosureFacts<'_>> {
        self.world.facts().closure(owner, ordinal)
    }

    fn coroutine(&self, owner: ItemKey, ordinal: u32) -> Option<blaze_build::CoroutineFacts<'_>> {
        self.world.facts().coroutine(owner, ordinal)
    }

    fn coroutine_state(&self, owner: ItemKey, ordinal: u32, args: &[PTy], ground: PTys<'_>) -> Result<Option<blaze_build::StateShape>, Missing> {
        let answer = self.world.facts().coroutine_state(owner, ordinal, args, ground);
        self.log.ask(ReadKind::CoroutineState, owner, u64::from(ordinal), args, state_answer(answer));
        answer
    }

    fn coroutine_niche(&self, owner: ItemKey, ordinal: u32, args: &[PTy], ground: PTys<'_>) -> Result<Option<blaze_build::StateNiche>, Missing> {
        let answer = self.world.facts().coroutine_niche(owner, ordinal, args, ground);
        self.log.ask(ReadKind::CoroutineNiche, owner, u64::from(ordinal), args, niche_answer(answer));
        answer
    }

    /// Named by the head that made the opaque, `(owner, index)` (`Adts::opaque_of`), never by
    /// the opaque's own key: a fresh program knows an opaque only once that head is made (a fn
    /// declared in a body, core's `for_each`'s inner `call`, is made only when asked), and from
    /// the row the verifier makes it, by name, before it asks (make_one.rs `verify_instance`).
    /// Asked with no such head, the read is of a record not made: `Unmade` (D194).
    fn opaque_hidden(&self, opaque: ItemKey, args: &[PTy], ground: &mut PortableTys<'_>) -> Result<PTy, BuildError> {
        let answer = self.world.facts().opaque_hidden(opaque, args, ground);
        match self.world.opaque_of(opaque) {
            Some((owner, index)) => self.log.ask(ReadKind::OpaqueHidden, owner, u64::from(index), args, ty_answer(ReadKind::OpaqueHidden, &answer, ground.view(), self.log.alloc)),
            None => self.log.ask(ReadKind::OpaqueHidden, opaque, 0, args, Err(Stop::Unmade(opaque))),
        }
        answer
    }
}

impl Adts for Recorded<'_, '_> {
    // The code key already includes the emission ISA. Its pointer width
    // is therefore fixed before replay asks the per-item questions.
    fn target_layout(&self) -> blaze_build::layout::TargetLayout {
        self.world.target_layout()
    }

    fn fn_call_sig(&self, item: ItemKey) -> Option<blaze_typeck::FnSig<'_>> {
        let sig = self.world.fn_call_sig(item);
        let digest = answer_with(ReadKind::Abi, |w| {
            let Some(sig) = sig else {
                w.part(&None::<()>);
                return Ok(());
            };
            let inputs = sig.inputs.get(..sig.explicit_input_count()).ok_or(Stop::Malformed)?;
            w.some_with(|w| {
                w.seq_with(inputs, |w, &ty| term(w, ty, sig.types, self.log.alloc))?;
                Ok::<(), Stop>(())
            })?;
            Ok(())
        });
        self.log.ask(ReadKind::Abi, item, 1, &[], digest);
        sig
    }

    fn call_arg_binding(&self, owner: ItemKey, call: ExprId) -> Option<&blaze_typeck::ArgBindingPlan> {
        // Derived from the owner's argument labels and the checked parameter-name read.
        self.world.call_arg_binding(owner, call)
    }

    fn fn_param_default(&self, item: ItemKey, slot: usize) -> Option<blaze_build::ParamDefault> {
        let default = self.world.fn_param_default(item, slot);
        let Ok(index) = u32::try_from(slot) else {
            self.log.stop(ReadsError::TooMany);
            return default;
        };
        let value = default.map(|d| match d {
            blaze_build::ParamDefault::Scalar(bits) => (Some(bits), None),
            blaze_build::ParamDefault::Thunk(key) => (None, Some(Item(key))),
        });
        self.log.ask(ReadKind::Abi, item, 2 + u64::from(index), &[], Ok(answer(ReadKind::Abi, &value)));
        default
    }

    fn adt(&self, key: ItemKey) -> Option<Adt<'_>> {
        let answer = self.world.adt(key);
        self.log.ask(ReadKind::Adt, key, 0, &[], adt_answer(answer, self.log.alloc));
        answer
    }

    // No row: it names the `OpaqueHidden` question itself (`Recorded::opaque_hidden`).
    fn opaque_of(&self, opaque: ItemKey) -> Option<(ItemKey, u32)> {
        self.world.opaque_of(opaque)
    }

    fn int_lit(&self, owner: ItemKey, expr: ExprId) -> Option<u128> {
        self.world.int_lit(owner, expr)
    }

    fn int_pat(&self, owner: ItemKey, pat: PatId) -> Option<u128> {
        self.world.int_pat(owner, pat)
    }

    fn float_pat(&self, owner: ItemKey, pat: PatId) -> Option<u128> {
        self.world.float_pat(owner, pat)
    }

    fn str_pat(&self, owner: ItemKey, pat: PatId) -> Option<&[u8]> {
        self.world.str_pat(owner, pat)
    }

    fn float_lit(&self, owner: ItemKey, expr: ExprId) -> Option<u128> {
        self.world.float_lit(owner, expr)
    }

    fn byte_str(&self, owner: ItemKey, expr: ExprId) -> Option<&[u8]> {
        self.world.byte_str(owner, expr)
    }

    fn lang_fn(&self, name: &str) -> Option<ItemKey> {
        self.world.lang_fn(name)
    }

    fn type_names(&self) -> Option<&dyn blaze_build::type_name::TypeNames> {
        self.world.type_names()
    }

    fn panic(&self) -> blaze_build::Panic {
        self.world.panic()
    }

    fn nounwind(&self, owner: ItemKey) -> Option<bool> {
        let answer = self.world.nounwind(owner);
        self.log.ask(ReadKind::Nounwind, owner, 0, &[], Ok(self::answer(ReadKind::Nounwind, &answer)));
        answer
    }

    fn fn_attrs(&self, owner: ItemKey) -> blaze_lir::func::FnAttrs {
        self.world.fn_attrs(owner)
    }

    fn overflow_checks(&self) -> blaze_build::OverflowChecks {
        self.world.overflow_checks()
    }

    fn ub_checks(&self) -> blaze_build::UbChecks {
        self.world.ub_checks()
    }

    fn fn_trait_method(&self, which: blaze_build::FnTrait) -> Option<ItemKey> {
        self.world.fn_trait_method(which)
    }

    fn future_poll(&self) -> Option<ItemKey> {
        self.world.future_poll()
    }

    fn async_items(&self) -> Option<blaze_build::AsyncItems> {
        self.world.async_items()
    }

    fn deref_fn(&self, mutbl: Mutbl) -> Option<ItemKey> {
        self.world.deref_fn(mutbl)
    }

    fn index_fn(&self, mutbl: Mutbl) -> Option<ItemKey> {
        self.world.index_fn(mutbl)
    }

    fn lang_adt(&self, item: LangItem) -> Option<ItemKey> {
        self.world.lang_adt(item)
    }

    fn object_trait(&self, t: ItemKey) -> Option<blaze_build::vtable::ObjectTrait<'_>> {
        let answer = self.world.object_trait(t);
        let digest = self::answer(ReadKind::ObjectTrait, &answer.as_ref().map(|it| it.shape));
        self.log.ask(ReadKind::ObjectTrait, t, 0, &[], Ok(digest));
        answer
    }

    fn drop_impl(&self, ty: PTy, ground: &mut PortableTys<'_>) -> Result<Option<ItemKey>, BuildError> {
        let answer = self.world.drop_impl(ty, ground);
        self.log.ask(ReadKind::DropImpl, ItemKey(0), 0, &[ty], Ok(drop_answer(&answer)));
        answer
    }

    fn drop_with_impl(&self, ty: PTy, context: PTy, ground: &mut PortableTys<'_>) -> Result<Instance, BuildError> {
        let result = self.world.drop_with_impl(ty, context, ground);
        let kind = ReadKind::DropWithImpl;
        let mut name = guard(CapVec::new(), self.log.alloc);
        let read: Read<&[u8], Refused> = match &result {
            Ok(instance) => {
                with alloc = self.log.alloc {
                    if let Err(why) = encode_instance_into(instance.item, instance.args, ground.view(), &mut name.0) {
                        self.log.stop(ReadsError::Symbol { kind, item: instance.item, why });
                        return result;
                    }
                }
                Read::Have(name.0.as_slice())
            }
            Err(why) => Read::Refused(Refused::of_build(why)),
        };
        self.log.ask(kind, ItemKey(0), 0, &[ty, context], Ok(answer(kind, &read)));
        result
    }

    fn abi(&self, item: ItemKey) -> Option<Abi> {
        let answer = self.world.abi(item);
        self.log.ask(ReadKind::Abi, item, 0, &[], Ok(abi_answer(answer)));
        answer
    }

    fn fn_sig_meta(&self, item: ItemKey) -> blaze_build::FnSigMeta<'_> {
        blaze_build::FnSigMeta {
            fn_mode: self.fn_mode(item),
            c_variadic: self.c_variadic(item),
            legacy_const_generics: self.legacy_const_generics(item),
        }
    }

    fn c_variadic(&self, item: ItemKey) -> Option<u32> {
        let answer = self.world.c_variadic(item);
        self.log.ask(ReadKind::CVariadic, item, 0, &[], Ok(self::answer(ReadKind::CVariadic, &answer)));
        answer
    }

    fn legacy_const_generics(&self, item: ItemKey) -> &[u32] {
        let answer = self.world.legacy_const_generics(item);
        self.log.ask(ReadKind::LegacyConstGenerics, item, 0, &[], Ok(self::answer(ReadKind::LegacyConstGenerics, &Seq(answer))));
        answer
    }

    fn str_lit(&self, owner: ItemKey, expr: ExprId) -> Option<&str> {
        self.world.str_lit(owner, expr)
    }

    fn intrinsic(&self, item: ItemKey) -> Option<Intrinsic> {
        self.world.intrinsic(item)
    }

    fn witness_builtin(&self, item: ItemKey) -> Option<blaze_build::WitnessBuiltin> {
        self.world.witness_builtin(item)
    }

    fn facts(&self) -> &dyn LayoutFacts {
        self
    }

    fn static_item(&self, item: ItemKey) -> Option<StaticItem> {
        let answer = self.world.static_item(item);
        self.log.ask(ReadKind::Static, item, 0, &[], Ok(static_answer(answer)));
        answer
    }

    fn const_value(&self, item: ItemKey, args: &[PTy]) -> Option<&DataRecord<Global>> {
        let answer = self.world.const_value(item, args);
        self.log.ask(ReadKind::Const, item, 0, args, Ok(data_answer(ReadKind::Const, answer)));
        answer
    }

    fn const_block_value(&self, owner: ItemKey, block: ExprId, args: &[PTy]) -> Option<&DataRecord<Global>> {
        let answer = self.world.const_block_value(owner, block, args);
        self.log.ask(ReadKind::ConstBlock, owner, u64::from(block.0), args, Ok(data_answer(ReadKind::ConstBlock, answer)));
        answer
    }

    fn promoted_value(&self, owner: ItemKey, borrow: ExprId, args: &[PTy]) -> Option<&DataRecord<Global>> {
        let answer = self.world.promoted_value(owner, borrow, args);
        self.log.ask(ReadKind::Promoted, owner, u64::from(borrow.0), args, Ok(data_answer(ReadKind::Promoted, answer)));
        answer
    }

    fn const_fn_instance(&self, key: InstanceKey, ground: &mut PortableTys<'_>) -> Option<Instance> {
        self.world.const_fn_instance(key, ground)
    }

    fn const_vtable_ref(&self, key: blaze_build::vtable::VtableKey, ground: &mut PortableTys<'_>) -> Option<blaze_build::vtable::VtableRef> {
        self.world.const_vtable_ref(key, ground)
    }

    fn format_template(&self, owner: ItemKey, expr: ExprId) -> Option<&[blaze_build::FmtPiece<'_>]> {
        self.world.format_template(owner, expr)
    }

    fn fmt_argument_new(&self, trait_: blaze_typeck::FmtTrait) -> Option<ItemKey> {
        self.world.fmt_argument_new(trait_)
    }

    fn fmt_argument_adt(&self) -> Option<ItemKey> {
        self.world.fmt_argument_adt()
    }

    fn track_caller(&self, instance: Instance, ground: &mut PortableTys<'_>) -> Result<Option<bool>, BuildError> {
        let answer = self.world.track_caller(instance, ground);
        match ground.view().list(instance.args) {
            Ok(args) => {
                self.log.ask(ReadKind::TrackCaller, instance.item, 0, args, track_caller_answer(&answer, instance.item));
            }
            Err(_) => self.log.stop(ReadsError::Malformed { kind: ReadKind::TrackCaller, item: instance.item }),
        }
        answer
    }

    fn item_track_caller(&self, item: ItemKey) -> Option<bool> {
        let answer = self.world.item_track_caller(item);
        self.log.ask(ReadKind::TrackCaller, item, 1, &[], track_caller_answer(&Ok(answer), item));
        answer
    }

    fn caller_site(&self, owner: ItemKey, expr: ExprId) -> Result<blaze_build::CallerSite<'_>, blaze_build::SiteGap> {
        self.world.caller_site(owner, expr)
    }

    fn caller_site_at(&self, owner: ItemKey, offset: u32) -> Result<blaze_build::CallerSite<'_>, blaze_build::SiteGap> {
        self.world.caller_site_at(owner, offset)
    }

    /// Not logged, as `caller_site`: the builder asks it only of the body's own owner (a
    /// `Fn*` shim's `Fn*` method, blaze-build walk/track_caller.rs `shim_caller_arg`), so the
    /// site is of the item the record is named by and item-relative (rule 71).
    fn def_site(&self, item: ItemKey) -> Result<blaze_build::CallerSite<'_>, blaze_build::SiteGap> {
        self.world.def_site(item)
    }

    fn expr_site(&self, owner: ItemKey, expr: ExprId) -> Option<u32> {
        self.world.expr_site(owner, expr)
    }

    fn location_adt(&self) -> Option<ItemKey> {
        self.world.location_adt()
    }
}

/// Whether a found entry's read list still holds.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Verdict {
    /// Every row asked again and answered the same: the entry is today's.
    Holds,
    /// The first row answered otherwise: the entry is stale and is built again.
    Stale { kind: ReadKind, item: ItemKey },
    /// The first row not held could not be answered: `kind` of `item` reads the record of
    /// `unmade`, which is not made yet (a lazy front noted it: [`ReadsError::Unmade`]). A NEED,
    /// not a difference: the verifier makes what was noted and asks again (run/make_one.rs
    /// `verify_instance`); a record that cannot be made today (its item gone) leaves the entry
    /// stale. Nothing from such a round is kept in [`Answers`].
    Needs { kind: ReadKind, item: ItemKey, unmade: ItemKey },
}

/// The questions of a read list that are not `Adts` questions, answered by the walk's front
/// end as the build asked them: a call's instance (`Resolve`) and the C symbols
/// (`ForeignStatic`, `ForeignFn`).
pub trait Beyond {
    /// The instance a call of `item` at `args` runs, or the front end's refusal as it gave it
    /// (logged by [`ReadLog::ask_resolve`], which digests each refusal by its class).
    fn resolve(&mut self, item: ItemKey, args: List, ground: &mut PortableTys<'_>) -> Result<(ItemKey, List), ResolveError>;
    /// Static `item`'s C symbol (`None`: it has a record of its own).
    fn foreign_static(&mut self, item: ItemKey) -> Result<Option<&str>, ReadsError>;
    /// Callee `item`'s C symbol (`None`: it is no `extern` block's fn).
    fn foreign_fn(&mut self, item: ItemKey) -> Result<Option<&str>, ReadsError>;
    /// Coroutine `ordinal` of `owner` at `args` (a list of the verifier's ground table) laid
    /// out in full again, digested as the build digested it ([`laid_answer`]);
    /// [`ReadsError::Unanswered`] where it was not laid today.
    fn laid(&mut self, owner: ItemKey, ordinal: u32, args: List) -> Result<ContentId, ReadsError>;
    /// Trivia-free body text & resolved signature digest of canonicalized generic callee `item`
    /// (`front2::poly_canon::poly_body_text_digest`, verified from `head_row` without `check_one`).
    fn poly_body_text(&mut self, item: ItemKey, scratch: Alloc<'_>) -> Result<Option<ContentId>, ReadsError> {
        let _ = (item, scratch);
        Err(ReadsError::Unanswered { kind: ReadKind::PolyBodyText })
    }
}

struct AnswerQuestion<'a>(Covariant<'a, CapVec<u8>>);

impl core::borrow::Borrow<[u8]> for AnswerQuestion<'_> {
    fn borrow(&self) -> &[u8] {
        self.0.as_slice()
    }
}

impl Hash for AnswerQuestion<'_> {
    fn hash<H: core::hash::Hasher>(&self, state: &mut H) {
        self.0.as_slice().hash(state);
    }
}

impl PartialEq for AnswerQuestion<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.0.as_slice() == other.0.as_slice()
    }
}

impl Eq for AnswerQuestion<'_> {}

/// The answers one run found holding, keyed by their question bytes. A question many entries
/// ask (one ADT every instance over it lays out) is asked of the front end once a run. Only
/// an answer equal to a stored row's is kept: a run's facts do not move under it.
pub struct Answers<'a> {
    rows: Covariant<'a, blaze_hash::cap::Map<AnswerQuestion<'a>, ContentId>>,
}

impl<'a> Answers<'a> {
    pub fn new_in(alloc: Alloc<'a>) -> Answers<'a> {
        Answers {
            rows: Covariant::new(blaze_hash::cap::Map::new(), alloc),
        }
    }

    pub fn len(&self) -> usize {
        self.rows.len()
    }

    pub fn is_empty(&self) -> bool {
        self.rows.is_empty()
    }

    pub fn get(&self, question: &[u8]) -> Option<ContentId> {
        self.rows.get().0.get(question).copied()
    }

    pub fn keep(&mut self, question: &[u8], answer: ContentId) {
        if !self.rows.contains_key(question) {
            let alloc = self.rows.get().1;
            with alloc = alloc {
                let key = AnswerQuestion(Covariant::new(CapVec::from_slice(question), alloc));
                self.rows.insert(key, answer);
            }
        }
    }
}

/// Checks a stored read-list row's kind byte and 8-byte scalar prefix without decoding its
/// instance name, returning its [`ReadKind`].
pub fn valid_question_head(bytes: &[u8]) -> Result<ReadKind, ReadsError> {
    question_head(bytes).map(|(kind, _, _)| kind)
}

/// A stored row's question read back: its kind, its scalar (a variant, a name, an expression),
/// and its item and arguments decoded into `ground`. The one reader of a row's bytes.
pub fn question(bytes: &[u8], ground: &mut PortableTys<'_>, scratch: Alloc<'_>) -> Result<(ReadKind, u64, ItemKey, List), ReadsError> {
    let (kind, extra, name) = question_head(bytes)?;
    let (item, list) = decode_instance(name, ground, scratch).map_err(|why| ReadsError::Symbol { kind, item: ItemKey(0), why })?;
    Ok((kind, extra, item, list))
}

/// A row's kind and scalar, and the bytes of its instance name, nothing decoded.
fn question_head(bytes: &[u8]) -> Result<(ReadKind, u64, &[u8]), ReadsError> {
    let (&byte, rest) = bytes.split_first().ok_or(ReadsError::Question)?;
    let kind = ReadKind::of(byte).ok_or(ReadsError::Kind { byte })?;
    let extra = rest.get(..8).ok_or(ReadsError::Question)?;
    let scalar = u64::from_le_bytes(extra.try_into().map_err(|_| ReadsError::Question)?);
    Ok((kind, scalar, rest.get(8..).ok_or(ReadsError::Question)?))
}

/// What one verification did ([`verify_today`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Verified {
    pub verdict: Verdict,
    /// Rows asked of the front end.
    pub asked: u32,
    /// Rows answered by [`Answers`], asked of no one.
    pub known: u32,
}

/// Asks each row of the read list again through `world` (the same world the build is
/// handed) and `beyond`, its arguments decoded into `ground`; a row `known` holds is answered
/// there. With `each`, every row is asked though one differed (so a lazy front end notes every
/// head the list reads unmade, made in one round: run/make_one.rs `verify_instance`); without,
/// it stops at the first. A [`ReadKind::Laid`] row is answered by `beyond` laying the
/// coroutine again; its `CoroutineState` and `CoroutineNiche` rows by `world`, which holds the
/// states the caller laid again first. A row `beyond` cannot answer today
/// ([`ReadsError::Unanswered`]) does not hold. The
/// verdict names the first row answered otherwise, in the list's order.
///
/// `known` takes this entry's matching answers when every row held. On `Needs`, it keeps only
/// kinds whose answers are valid before the other rows' unmade facts are filled in.
/// `newly_kept` receives only rows newly added to `known`.
#[expect(clippy::too_many_arguments, reason = "verification takes a read cursor, today's facts, and explicit scratch")]
pub fn verify_today<'r>(
    rows: ReadRows<'r>,
    world: &dyn Adts,
    beyond: &mut dyn Beyond,
    known: &mut Answers<'_>,
    each: bool,
    ground: &mut PortableTys<'_>,
    scratch: Alloc<'_>,
    mut newly_kept: impl FnMut(ReadKind, &'r [u8], ContentId),
) -> Result<Verified, ReadsError> {
    let log = ReadLog::new(ReadPlant::None, scratch);
    let recorded = Recorded::new(world, &log);
    let mut args = Covariant::new(CapVec::new(), scratch);
    let mut out = Verified { verdict: Verdict::Holds, asked: 0, known: 0 };
    let mut held = guard(CapVec::new(), scratch);
    for row in rows {
        let (question, answer) = row.map_err(|_| ReadsError::Question)?;
        let (kind, extra, name) = question_head(question)?;
        // A row answered from `known` or a `Laid` row is named by no item: its name is not
        // decoded (that is the saving).
        let stale = |item: ItemKey, out: &mut Verified| {
            if out.verdict == Verdict::Holds {
                out.verdict = Verdict::Stale { kind, item };
            }
        };
        if let Some(today) = known.get(question) {
            out.known += 1;
            if today != answer {
                stale(ItemKey(0), &mut out);
                if !each {
                    return Ok(out);
                }
            }
            continue;
        }
        let (item, list) = decode_instance(name, ground, scratch).map_err(|why| ReadsError::Symbol { kind, item: ItemKey(0), why })?;
        args.clear();
        with alloc = scratch {
            args.extend_from_slice(ground.view().list(list).map_err(|_| ReadsError::Malformed { kind, item })?);
        }
        log.clear();
        out.asked += 1;
        match kind {
            ReadKind::Laid => {
                let ordinal = u32::try_from(extra).map_err(|_| ReadsError::Question)?;
                match beyond.laid(item, ordinal, list) {
                    Ok(laid) => log.ask_laid(item, ordinal, &args, laid),
                    // Not laid again today (its owner refused, a lay refused): the row does not
                    // hold, and the make that follows lays it and meets the refusal by name.
                    Err(ReadsError::Unanswered { .. }) => {
                        stale(item, &mut out);
                        if !each {
                            return Ok(out);
                        }
                        continue;
                    }
                    Err(e) => return Err(e),
                }
            }
            ReadKind::CoroutineState | ReadKind::CoroutineNiche => {
                let ordinal = u32::try_from(extra).map_err(|_| ReadsError::Question)?;
                if kind == ReadKind::CoroutineState {
                    let _ = recorded.coroutine_state(item, ordinal, &args, ground.view());
                } else {
                    let _ = recorded.coroutine_niche(item, ordinal, &args, ground.view());
                }
            }
            ReadKind::ForeignStatic | ReadKind::ForeignFn => {
                let today = if kind == ReadKind::ForeignStatic {
                    beyond.foreign_static(item)
                } else {
                    beyond.foreign_fn(item)
                };
                match today {
                    Ok(symbol) if kind == ReadKind::ForeignStatic => log.ask_foreign_static(item, symbol),
                    Ok(symbol) => log.ask_foreign_fn(item, symbol),
                    // Not answerable today: the row does not hold, and the make that follows
                    // meets the question itself.
                    Err(ReadsError::Unanswered { .. }) => {
                        stale(item, &mut out);
                        if !each {
                            return Ok(out);
                        }
                        continue;
                    }
                    Err(e) => return Err(e),
                }
            }
            ReadKind::FnMode => {
                recorded.fn_mode(item);
            }
            ReadKind::CVariadic => {
                recorded.c_variadic(item);
            }
            ReadKind::LegacyConstGenerics => {
                recorded.legacy_const_generics(item);
            }
            ReadKind::Adt => {
                LayoutFacts::adt(&recorded, item);
            }
            ReadKind::Repr => {
                let _ = recorded.repr(item);
            }
            ReadKind::Discriminant => {
                let variant = u32::try_from(extra).map_err(|_| ReadsError::Question)?;
                let _ = recorded.discriminant(item, variant);
            }
            ReadKind::ValidRange => {
                let _ = recorded.valid_range(item);
            }
            ReadKind::Normalize => {
                let _ = recorded.normalize(item, Name(extra), &args, ground);
            }
            // Named by its owner row (`Recorded::opaque_hidden`): the opaque is that row's.
            ReadKind::OpaqueHidden => {
                let index = u32::try_from(extra).map_err(|_| ReadsError::Question)?;
                let _ = recorded.opaque_hidden(crate::front2::keys::opaque_of_row(item, index), &args, ground);
            }
            ReadKind::Const => {
                recorded.const_value(item, &args);
            }
            ReadKind::ConstBlock | ReadKind::Promoted => {
                let expr = ExprId(u32::try_from(extra).map_err(|_| ReadsError::Question)?);
                if kind == ReadKind::ConstBlock {
                    recorded.const_block_value(item, expr, &args);
                } else {
                    recorded.promoted_value(item, expr, &args);
                }
            }
            ReadKind::Static => {
                recorded.static_item(item);
            }
            ReadKind::ObjectTrait => {
                recorded.object_trait(item);
            }
            ReadKind::DropImpl => {
                let &[ty] = args.as_slice() else { return Err(ReadsError::Question) };
                let _ = recorded.drop_impl(ty, ground);
            }
            ReadKind::DropWithImpl => {
                let &[ty, context] = args.as_slice() else { return Err(ReadsError::Question) };
                let _ = recorded.drop_with_impl(ty, context, ground);
            }
            ReadKind::Abi => match extra {
                0 => { recorded.abi(item); }
                1 => { recorded.fn_call_sig(item); }
                2..=u64::MAX => {
                    let slot = u32::try_from(extra - 2).map_err(|_| ReadsError::Question)?;
                    recorded.fn_param_default(item, blaze_own::blaze_int::idx(slot));
                }
            },
            ReadKind::Nounwind => {
                recorded.nounwind(item);
            }
            ReadKind::TrackCaller => {
                if extra == 1 {
                    let _ = recorded.item_track_caller(item);
                } else {
                    let _ = recorded.track_caller(Instance { item, args: list }, ground);
                }
            }
            ReadKind::Resolve => {
                let resolved = beyond.resolve(item, list, ground);
                log.ask_resolve(Instance { item, args: list }, resolved, ground.view(), scratch);
            }
            ReadKind::PolyBodyText => match beyond.poly_body_text(item, scratch) {
                Ok(digest) => log.ask_poly_body_text(item, digest),
                Err(ReadsError::Unanswered { .. }) => {
                    stale(item, &mut out);
                    if !each {
                        return Ok(out);
                    }
                    continue;
                }
                Err(e) => return Err(e),
            },
        }
        let today = match log.only_answer(kind, item) {
            Ok(today) => today,
            // Asked before the record it reads was made: no answer to compare, a need (a lazy
            // front noted it for `make_asked`), never a digest of a default (D194).
            Err(ReadsError::Unmade { kind, item, unmade }) => {
                if out.verdict == Verdict::Holds {
                    out.verdict = Verdict::Needs { kind, item, unmade };
                }
                if !each {
                    return Ok(out);
                }
                continue;
            }
            Err(e) => return Err(e),
        };
        if today == answer {
            with alloc = scratch {
                held.0.push((kind, question, today));
            }
        } else {
            stale(item, &mut out);
            if !each {
                return Ok(out);
            }
        }
    }
    for &(kind, question, answer) in held.0.iter() {
        let keep = match out.verdict {
            Verdict::Holds => true,
            // These answers can be retained across rounds because the verifier has resolved
            // the question without relying on a fact that may change when heads are made.
            Verdict::Needs { .. } => !matches!(
                kind,
                ReadKind::Adt | ReadKind::Const | ReadKind::ConstBlock | ReadKind::Promoted
                    | ReadKind::DropWithImpl | ReadKind::Laid | ReadKind::CoroutineState
                    | ReadKind::CoroutineNiche
            ),
            Verdict::Stale { .. } => false,
        };
        if keep {
            known.keep(question, answer);
            newly_kept(kind, question, answer);
        }
    }
    Ok(out)
}

/// [`verify_today`] for the whole-program walk (run.rs `build_from`): `resolve` answers a
/// `Resolve` row as that walk resolves a call; a C symbol's row does not hold
/// ([`ReadsError::Unanswered`]: that walk records none). Stops at the first row answered
/// otherwise; nothing is kept between entries.
pub fn verify(
    entry: &EntryView<'_>,
    world: &dyn Adts,
    resolve: &mut dyn FnMut(ItemKey, List, &mut PortableTys<'_>) -> Result<(ItemKey, List), ResolveError>,
    ground: &mut PortableTys<'_>,
    scratch: Alloc<'_>,
) -> Result<Verdict, ReadsError> {
    struct Calls<'r>(&'r mut dyn FnMut(ItemKey, List, &mut PortableTys<'_>) -> Result<(ItemKey, List), ResolveError>);
    impl Beyond for Calls<'_> {
        fn resolve(&mut self, item: ItemKey, args: List, ground: &mut PortableTys<'_>) -> Result<(ItemKey, List), ResolveError> {
            (self.0)(item, args, ground)
        }
        fn foreign_static(&mut self, _: ItemKey) -> Result<Option<&str>, ReadsError> {
            Err(ReadsError::Unanswered { kind: ReadKind::ForeignStatic })
        }
        fn foreign_fn(&mut self, _: ItemKey) -> Result<Option<&str>, ReadsError> {
            Err(ReadsError::Unanswered { kind: ReadKind::ForeignFn })
        }
        // That walk lays no state again before it verifies: a part's entry is made again.
        fn laid(&mut self, _: ItemKey, _: u32, _: List) -> Result<ContentId, ReadsError> {
            Err(ReadsError::Unanswered { kind: ReadKind::Laid })
        }
    }
    let mut known = Answers::new_in(scratch);
    verify_today(entry.reads(), world, &mut Calls(resolve), &mut known, false, ground, scratch, |_, _, _| {})
        .map(|v| v.verdict)
}

#[cfg(test)]
mod tests {
    use super::{
        ANSWER, Abi, Adt, Adts, Answers, Beyond, BuildError, ByHash, ContentId, DataRecord,
        ExprId, Global, Hash, Instance, IntRepr, ItemKey, KIND, LayoutFacts, List, Mutbl,
        Name, PNode, PTy, PTys, PortableTys, Read, ReadKind, ReadLog, ReadPlant, ReadsError,
        Refusal, Refused, ReprAttrs, ResolveError, StaticItem, Stop, TERM_DAG_V1, TERM_EDGES,
        TERM_END, TERM_NODES, TermOut, VALUE, Verdict, Verified, abi_answer, adt_answer,
        answer, data_answer, drop_answer, fmt, question_head, repr_answer, resolve_answer,
        static_answer, term, term_tag, track_caller_answer, ty_answer, verify_today,
    };

    #[test]
    fn read_kind_wire_bytes_round_trip() {
        for kind in ReadKind::ALL {
            assert_eq!(ReadKind::of(kind.wire_byte()), Some(kind));
        }
        assert_eq!(ReadKind::of(0), None);
        assert_eq!(ReadKind::of(27), None);
    }

    #[test]
    fn question_head_requires_the_whole_scalar_and_preserves_the_name() {
        let bytes = [ReadKind::Adt.wire_byte(), 1, 2, 3, 4, 5, 6, 7, 8, 9, 10];
        for len in 0..9 {
            assert!(matches!(question_head(&bytes[..len]), Err(ReadsError::Question)));
        }
        let (kind, scalar, name) = crate::must_ok(question_head(&bytes), "complete question head");
        assert_eq!(kind, ReadKind::Adt);
        assert_eq!(scalar, 0x0807_0605_0403_0201);
        assert_eq!(name, &[9, 10]);
    }

    #[test]
    fn every_term_variant_has_a_distinct_tag() {
        use blaze_typeck::{FloatTy, FnPtrHeader, IntTy, RecordSchema, UintTy};
        let p = PTy(0);
        let l = List::EMPTY;
        let k = ItemKey(0);
        let fixtures = [
            PNode::Bool,
            PNode::Char,
            PNode::Int(IntTy::I8),
            PNode::Uint(UintTy::U8),
            PNode::Float(FloatTy::F32),
            PNode::Str,
            PNode::Never,
            PNode::Tuple(l),
            PNode::Record(RecordSchema::EMPTY, l),
            PNode::Union(l),
            PNode::Ref(Mutbl::Not, p),
            PNode::OutRef(p),
            PNode::Ptr(Mutbl::Not, p),
            PNode::Array(p, p),
            PNode::Slice(p),
            PNode::Pat(p, l),
            PNode::Adt(k, l),
            PNode::FnDef(k, l),
            PNode::FnPtr(l, FnPtrHeader::RUST),
            PNode::Closure { owner: k, ordinal: 0, args: l },
            PNode::Future(ExprId(0), p, p),
            PNode::Coroutine { owner: k, ordinal: 0, args: l },
            PNode::Param(0),
            PNode::Alias { trait_: k, name: Name(0), args: l },
            PNode::Opaque(k, l),
            PNode::Infer,
            PNode::Error,
            PNode::ConstValue { ty: p, bits: 0 },
            PNode::ConstParam(0),
            PNode::Dynamic(l),
            PNode::ExTrait(k, l),
            PNode::ExProj { trait_: k, name: Name(0), args: l, term: p },
            PNode::ExAuto(k),
            PNode::Foreign(k),
        ];
        let mut seen = [false; 256];
        assert_ne!(TERM_DAG_V1, TERM_END);
        seen[usize::from(TERM_DAG_V1)] = true;
        seen[usize::from(TERM_END)] = true;
        for (index, &node) in fixtures.iter().enumerate() {
            // Keep the fixture list exhaustive independently of the wire tag assignment.
            let fixture = match node {
                PNode::Bool => 0,
                PNode::Char => 1,
                PNode::Int(..) => 2,
                PNode::Uint(..) => 3,
                PNode::Float(..) => 4,
                PNode::Str => 5,
                PNode::Never => 6,
                PNode::Tuple(..) => 7,
                PNode::Record(..) => 8,
                PNode::Union(..) => 9,
                PNode::Ref(..) => 10,
                PNode::OutRef(..) => 11,
                PNode::Ptr(..) => 12,
                PNode::Array(..) => 13,
                PNode::Slice(..) => 14,
                PNode::Pat(..) => 15,
                PNode::Adt(..) => 16,
                PNode::FnDef(..) => 17,
                PNode::FnPtr(..) => 18,
                PNode::Closure { .. } => 19,
                PNode::Future(..) => 20,
                PNode::Coroutine { .. } => 21,
                PNode::Param(..) => 22,
                PNode::Alias { .. } => 23,
                PNode::Opaque(..) => 24,
                PNode::Infer => 25,
                PNode::Error => 26,
                PNode::ConstValue { .. } => 27,
                PNode::ConstParam(..) => 28,
                PNode::Dynamic(..) => 29,
                PNode::ExTrait(..) => 30,
                PNode::ExProj { .. } => 31,
                PNode::ExAuto(..) => 32,
                PNode::Foreign(..) => 33,
            };
            assert_eq!(index, fixture);
            let tag = term_tag(node);
            assert!(!seen[usize::from(tag)], "duplicate tag {tag} for {node:?}");
            seen[usize::from(tag)] = true;
        }
    }

    // Record exact typed parts, including the boundaries of TermOut calls.
    #[derive(Debug, Default, PartialEq, Eq)]
    struct TermTape(Vec<Vec<u8>>);

    impl TermOut for TermTape {
        fn node(&mut self, value: impl Hash) {
            let mut buf = [0u8; 256];
            let mut tape = blaze_ids::key::Tape::new(&mut buf);
            tape.part(&ByHash(value));
            let Ok(bytes) = tape.bytes() else { panic!("term part exceeds tape") };
            self.0.push(bytes.to_vec());
        }
    }

    #[test]
    fn diamond_terms_are_linear_and_independent_of_sharing() {
        let alloc = blaze_own::testing::heap().alloc();
        let encode = |root, types: PTys<'_>| {
            let mut tape = TermTape::default();
            crate::must_ok(term(&mut tape, root, types, alloc), "depth 30 fits the DAG budget");
            tape
        };
        let mut table = PortableTys::new_in(alloc);
        let mut root = crate::must_ok(table.intern(PNode::Bool), "leaf");
        for level in 1..=30 {
            let pair = crate::must_ok(table.intern_list(&[root, root]), "shared children");
            root = crate::must_ok(table.intern(PNode::Tuple(pair)), "tuple");
            if level == 16 {
                // Fully expand the diamond into 131071 handles, but only 17 definitions.
                let leaves = 1u32 << 16;
                let mut nodes = std::vec![PNode::Bool; blaze_own::blaze_int::idx(leaves)];
                let mut lists = Vec::new();
                for i in 0..leaves - 1 {
                    lists.extend_from_slice(&[PTy(2 * i), PTy(2 * i + 1)]);
                    nodes.push(PNode::Tuple(List { start: 2 * i, len: 2 }));
                }
                let expanded = encode(PTy(2 * leaves - 2), PTys::flat(&nodes, &lists));
                assert_eq!(expanded, encode(root, table.view()));
            }
        }
        let shared = encode(root, table.view());
        // Prefix, leaf, 30 tuples (tag, length, two ordinals), end.
        assert_eq!(shared.0.len(), 1 + 1 + 30 * 4 + 1);

        // Flat views can have multiple handles for the same structure. Use two copies
        // at every level, disjoint list offsets, and an unrelated node at index zero.
        let mut nodes = std::vec![PNode::Never, PNode::Bool, PNode::Bool];
        let mut lists = Vec::new();
        for level in 0..30u32 {
            for copy in 0..2u32 {
                lists.extend_from_slice(&[PTy(2 * level + 1), PTy(2 * level + 2)]);
                nodes.push(PNode::Tuple(List { start: 4 * level + 2 * copy, len: 2 }));
            }
        }
        let flat = PTy(61);
        assert_eq!(shared, encode(flat, PTys::flat(&nodes, &lists)));
        nodes[2] = PNode::Char;
        let different = encode(flat, PTys::flat(&nodes, &lists));
        assert_ne!(shared, different);
        lists.swap(0, 1);
        assert_ne!(different, encode(flat, PTys::flat(&nodes, &lists)), "child order matters");
    }

    struct TermCount(usize);

    impl TermOut for TermCount {
        fn node(&mut self, _: impl Hash) {
            self.0 += 1;
        }
    }

    #[test]
    fn shared_pattern_lists_charge_full_arity_before_descent() {
        let alloc = blaze_own::testing::heap().alloc();
        let depth = 1024u32;
        let arity = TERM_EDGES / blaze_own::blaze_int::idx(depth);
        let ranges = List { start: 0, len: crate::must_ok(u32::try_from(arity - 1), "pattern arity fits u32") };
        let lists = std::vec![PTy(0); arity - 1];
        let mut nodes = std::vec![PNode::Bool];
        for i in 0..=depth {
            nodes.push(PNode::Pat(PTy(i), ranges));
        }
        let types = PTys::flat(&nodes, &lists);
        let mut refused = TermCount(0);
        assert_eq!(term(&mut refused, PTy(depth + 1), types, alloc), Err(Stop::TooLarge));
        assert_eq!(refused.0, 1, "only the version precedes refusal");

        let small = 32u32;
        let mut count = TermCount(0);
        crate::must_ok(term(&mut count, PTy(small), types, alloc), "shared lists fit");
        assert_eq!(count.0, 3 + blaze_own::blaze_int::idx(small) * (2 + arity));
    }

    #[test]
    fn shallow_tuple_charges_each_fresh_definition() {
        let alloc = blaze_own::testing::heap().alloc();
        let len = crate::must_ok(u32::try_from(TERM_NODES), "node limit fits u32");
        let mut nodes: Vec<_> = (0..len).map(PNode::Param).collect();
        let lists: Vec<_> = (0..len).map(PTy).collect();
        nodes.push(PNode::Tuple(List { start: 0, len }));
        let mut count = TermCount(0);
        assert_eq!(term(&mut count, PTy(len), PTys::flat(&nodes, &lists), alloc), Err(Stop::TooLarge));
        assert_eq!(count.0, 1 + 2 * TERM_NODES, "all parameters fit, the tuple does not");
    }

    #[test]
    fn cyclic_term_is_malformed() {
        let alloc = blaze_own::testing::heap().alloc();
        let nodes = [PNode::Slice(PTy(0))];
        assert_eq!(term(&mut TermTape::default(), PTy(0), PTys::flat(&nodes, &[]), alloc), Err(Stop::Malformed));
    }

    #[test]
    fn verify_today_reports_only_newly_kept_rows() {
        struct ForeignFns(u128);
        impl Adts for ForeignFns {
            fn target_layout(&self) -> blaze_build::layout::TargetLayout {
                blaze_build::layout::TargetLayout::new(blaze_build::layout::PtrBytes::B4)
            }

            fn fn_param_default(&self, item: ItemKey, slot: usize) -> Option<blaze_build::ParamDefault> {
                assert_eq!((item, slot), (ItemKey(3), 1));
                Some(blaze_build::ParamDefault::Scalar(self.0))
            }
            fn adt(&self, _: ItemKey) -> Option<Adt<'_>> {
                panic!("unexpected ADT question")
            }
            fn overflow_checks(&self) -> blaze_build::OverflowChecks {
                blaze_build::OverflowChecks::On
            }
            fn ub_checks(&self) -> blaze_build::UbChecks {
                blaze_build::UbChecks::On
            }
            fn drop_impl(&self, _: PTy, _: &mut PortableTys<'_>) -> Result<Option<ItemKey>, BuildError> {
                panic!("unexpected Drop question")
            }
            fn facts(&self) -> &dyn LayoutFacts {
                panic!("unexpected layout question")
            }
        }
        impl Beyond for ForeignFns {
            fn resolve(&mut self, _: ItemKey, _: List, _: &mut PortableTys<'_>) -> Result<(ItemKey, List), ResolveError> {
                panic!("unexpected resolve question")
            }
            fn foreign_static(&mut self, _: ItemKey) -> Result<Option<&str>, ReadsError> {
                panic!("unexpected foreign static question")
            }
            fn foreign_fn(&mut self, item: ItemKey) -> Result<Option<&str>, ReadsError> {
                assert_eq!(item, ItemKey(2), "the known row must bypass the front end");
                Ok(Some("free"))
            }
            fn laid(&mut self, _: ItemKey, _: u32, _: List) -> Result<ContentId, ReadsError> {
                panic!("unexpected coroutine question")
            }
        }

        let alloc = blaze_own::testing::heap().alloc();
        let mut ground = PortableTys::new_in(alloc);
        let log = ReadLog::new(ReadPlant::None, alloc);
        log.ask_foreign_fn(ItemKey(1), Some("malloc"));
        log.ask_foreign_fn(ItemKey(2), Some("free"));
        let reads = crate::must_ok(log.seal(&mut ground, alloc), "seal reads");
        let stub = crate::must_ok(
            crate::body_ids::make_lir_stub_entry(&mut [], &[], &[], &mut [], &mut [], &reads, alloc),
            "encode stub",
        );
        let view = crate::must_ok(crate::body_ids::LirStubView::read(stub.as_slice()), "read stub");
        let mut rows = view.reads();
        let (warm_question, warm_answer) = crate::must_ok(crate::must_some(rows.next(), "warm row"), "valid row");
        let cold_row = crate::must_ok(crate::must_some(rows.next(), "cold row"), "valid row");
        let mut known = Answers::new_in(alloc);
        known.keep(warm_question, warm_answer);

        let mut newly_kept = None;
        let first = crate::must_ok(
            verify_today(
                view.reads(), &ForeignFns(5000), &mut ForeignFns(5000), &mut known, true, &mut ground, alloc,
                |kind, question, answer| {
                    assert_eq!(kind, ReadKind::ForeignFn);
                    assert!(newly_kept.replace((question, answer)).is_none());
                },
            ),
            "verify mixed reads",
        );
        assert_eq!(first, Verified { verdict: Verdict::Holds, asked: 1, known: 1 });
        assert_eq!(newly_kept, Some(cold_row));

        let second = crate::must_ok(
            verify_today(
                view.reads(), &ForeignFns(5000), &mut ForeignFns(5000), &mut known, true, &mut ground, alloc,
                |_, _, _| panic!("known answers must not be published again"),
            ),
            "verify warm reads",
        );
        assert_eq!(second, Verified { verdict: Verdict::Holds, asked: 0, known: 2 });
        // Changing just a default invalidates a caller that omitted it, even
        // when the ABI and the caller's source text are identical.
        log.clear();
        let item = ItemKey(3);
        let previous = super::Recorded::new(&ForeignFns(4999), &log);
        assert_eq!(previous.target_layout().ptr_bits(), 32);
        assert_eq!(previous.fn_param_default(item, 1), Some(blaze_build::ParamDefault::Scalar(4999)));
        let reads = crate::must_ok(log.seal(&mut ground, alloc), "seal default read");
        let stub = crate::must_ok(
            crate::body_ids::make_lir_stub_entry(&mut [], &[], &[], &mut [], &mut [], &reads, alloc),
            "encode default read",
        );
        let view = crate::must_ok(crate::body_ids::LirStubView::read(stub.as_slice()), "read default");
        let changed = crate::must_ok(
            verify_today(view.reads(), &ForeignFns(5000), &mut ForeignFns(5000), &mut known, true, &mut ground, alloc, |_, _, _| {}),
            "verify changed default",
        );
        assert_eq!(changed.verdict, Verdict::Stale { kind: ReadKind::Abi, item });
    }

    /// Rule 21 on the read answers: a refused resolve never digests as "no impl" (the answer
    /// the build acts on), a refused `track_caller` never as `None` ("the world does not say"),
    /// and a question the world cannot answer yet is a need, no digest at all.
    #[test]
    fn refused_answers_digest_apart_from_none_and_no_impl() {
        let alloc = blaze_own::testing::heap().alloc();
        let ground = PortableTys::new_in(alloc);
        let called = Instance { item: ItemKey(5), args: List::EMPTY };
        let answer_of = |resolved: Result<(ItemKey, List), ResolveError>| {
            let log = ReadLog::new(ReadPlant::None, alloc);
            log.ask_resolve(called, resolved, ground.view(), alloc);
            log.only_answer(ReadKind::Resolve, called.item)
        };
        let no_impl = crate::must_ok(answer_of(Err(ResolveError::NoImpl { trait_: ItemKey(9), item: called.item })), "no impl is an answer");
        let overlap = crate::must_ok(answer_of(Err(ResolveError::Overlap { trait_: ItemKey(9), first: ItemKey(10), second: ItemKey(11) })), "a refusal is logged");
        let not_ground = crate::must_ok(answer_of(Err(ResolveError::NotGround { item: called.item })), "a refusal is logged");
        assert_ne!(no_impl, overlap, "an overlap must not verify against a row that read 'no impl'");
        assert_ne!(no_impl, not_ground, "an undecided resolve must not verify against a row that read 'no impl'");
        assert_ne!(overlap, not_ground, "each refusal is its own");
        assert_eq!(no_impl, resolve_answer(Read::Absent));
        assert_eq!(overlap, resolve_answer(Read::Refused(Refused::Overlap)));
        assert!(matches!(
            answer_of(Err(ResolveError::Missing(blaze_typeck::Question::Adt(ItemKey(12))))),
            Err(ReadsError::Unmade { kind: ReadKind::Resolve, .. })
        ));

        let refused = crate::must_ok(track_caller_answer(&Err(BuildError::Malformed { what: "test" }), ItemKey(5)), "a refusal is an answer");
        for value in [None, Some(false), Some(true)] {
            let read = crate::must_ok(track_caller_answer(&Ok(value), ItemKey(5)), "a value is an answer");
            assert_ne!(refused, read, "a refused track_caller must not read as {value:?}");
        }
        assert_ne!(refused, resolve_answer(Read::Refused(Refused::Build)), "each kind's refusal is its own");
        assert!(matches!(
            track_caller_answer(&Err(BuildError::Select(ResolveError::Missing(blaze_typeck::Question::Adt(ItemKey(12))))), ItemKey(5)),
            Err(Stop::Unmade(ItemKey(5)))
        ));
    }

    /// The oracle: the first two answers, by label, with one digest.
    fn twins(answers: &[(String, ContentId)]) -> Option<(String, String)> {
        for (i, (a, x)) in answers.iter().enumerate() {
            for (b, y) in &answers[i + 1..] {
                if x == y {
                    return Some((a.clone(), b.clone()));
                }
            }
        }
        None
    }

    fn label(what: &str, value: impl fmt::Debug) -> String {
        format!("{what} {value:?}")
    }

    /// Every refusal kind, a `BuildError` of each.
    fn build_refusals() -> [(Refused, BuildError); 5] {
        [
            (Refused::NoImpl, BuildError::Select(ResolveError::NoImpl { trait_: ItemKey(9), item: ItemKey(5) })),
            (Refused::Overlap, BuildError::Select(ResolveError::Overlap { trait_: ItemKey(9), first: ItemKey(10), second: ItemKey(11) })),
            (Refused::NotGround, BuildError::Select(ResolveError::NotGround { item: ItemKey(5) })),
            (Refused::Missing, BuildError::Select(ResolveError::Missing(blaze_typeck::Question::Adt(ItemKey(12))))),
            (Refused::Build, BuildError::Malformed { what: "test" }),
        ]
    }

    /// Rule 21, exhaustively over each kind's answer shapes: within one kind, distinct answers
    /// (each value, none, each refusal kind) digest apart, and one value under two kinds digests
    /// apart. The planted control maps a refusal to "none", the encoding 28ea1c9b2e fixed by
    /// hand: the oracle must catch it, or the test proves nothing.
    #[test]
    fn distinct_answers_of_one_kind_digest_apart() {
        assert!(blaze_ids::key::refusal_tags_distinct::<Refused>().is_ok(), "each refusal kind has its own tag");
        let alloc = blaze_own::testing::heap().alloc();
        let mut ground = PortableTys::new_in(alloc);
        let bool_ty = crate::must_ok(ground.intern(PNode::Bool), "a table takes bool");
        let char_ty = crate::must_ok(ground.intern(PNode::Char), "a table takes char");
        let mut by_kind: Vec<(ReadKind, Vec<(String, ContentId)>)> = Vec::new();

        let mut resolve = std::vec![(label("resolve", "absent"), resolve_answer(Read::Absent))];
        for name in [&b""[..], &b"a"[..], &b"ab"[..], &b"b"[..]] {
            resolve.push((label("resolve have", name), resolve_answer(Read::Have(name))));
        }
        for (i, &why) in Refused::ALL.iter().enumerate() {
            resolve.push((label("resolve refused", i), resolve_answer(Read::Refused(why))));
        }
        by_kind.push((ReadKind::Resolve, resolve));

        let mut track = Vec::new();
        for value in [None, Some(false), Some(true)] {
            track.push((label("track_caller", value), crate::must_ok(track_caller_answer(&Ok(value), ItemKey(5)), "an answer")));
        }
        for (i, (why, error)) in build_refusals().into_iter().enumerate() {
            // A `Missing` is a need of track_caller, no answer (the first test).
            if why != Refused::Missing {
                track.push((label("track_caller refused", i), crate::must_ok(track_caller_answer(&Err(error), ItemKey(5)), "an answer")));
            }
        }
        by_kind.push((ReadKind::TrackCaller, track));

        let mut drop = std::vec![(label("drop", "none"), drop_answer(&Ok(None)))];
        for item in [0, 1] {
            drop.push((label("drop impl", item), drop_answer(&Ok(Some(ItemKey(item))))));
        }
        for (i, (_, error)) in build_refusals().into_iter().enumerate() {
            drop.push((label("drop refused", i), drop_answer(&Err(error))));
        }
        by_kind.push((ReadKind::DropImpl, drop));

        let mut ty = std::vec![
            (label("normalize", "bool"), crate::must_ok(ty_answer(ReadKind::Normalize, &Ok(bool_ty), ground.view(), alloc), "bool digests")),
            (label("normalize", "char"), crate::must_ok(ty_answer(ReadKind::Normalize, &Ok(char_ty), ground.view(), alloc), "char digests")),
        ];
        for (i, (_, error)) in build_refusals().into_iter().enumerate() {
            ty.push((label("normalize refused", i), crate::must_ok(ty_answer(ReadKind::Normalize, &Err(error), ground.view(), alloc), "a refusal digests")));
        }
        by_kind.push((ReadKind::Normalize, ty));

        let mut symbol = std::vec![(label("symbol", "none"), answer(ReadKind::ForeignFn, &None::<&str>))];
        for s in ["", "a", "ab", "b"] {
            symbol.push((label("symbol", s), answer(ReadKind::ForeignFn, &Some(s))));
        }
        by_kind.push((ReadKind::ForeignFn, symbol));

        let mut poly = std::vec![(label("poly", "none"), answer(ReadKind::PolyBodyText, &None::<ContentId>))];
        for byte in [0u8, 1] {
            poly.push((label("poly", byte), answer(ReadKind::PolyBodyText, &Some(ContentId([byte; 32])))));
        }
        by_kind.push((ReadKind::PolyBodyText, poly));

        let abi = core::iter::once(None)
            .chain(Abi::ALL.into_iter().map(Some))
            .map(|a| (label("abi", a), abi_answer(a)))
            .collect();
        by_kind.push((ReadKind::Abi, abi));

        let mut statics = std::vec![(label("static", "none"), static_answer(None))];
        for bits in 0u8..8 {
            let s = StaticItem { thread_local: bits & 1 != 0, mutable: bits & 2 != 0, extern_weak: bits & 4 != 0 };
            statics.push((label("static", bits), static_answer(Some(s))));
        }
        by_kind.push((ReadKind::Static, statics));

        let mut repr = Vec::new();
        let ints = [None, Some(IntRepr::Signed(blaze_typeck::IntTy::I8)), Some(IntRepr::Unsigned(blaze_typeck::UintTy::U8)), Some(IntRepr::Signed(blaze_typeck::IntTy::I16))];
        for (i, int) in ints.into_iter().enumerate() {
            for packed in [None, Some(0u8), Some(1)] {
                let r = ReprAttrs { int, packed, ..ReprAttrs::default() };
                repr.push((label("repr", (i, packed)), repr_answer(r)));
            }
        }
        repr.push((label("repr", "c"), repr_answer(ReprAttrs { c: true, ..ReprAttrs::default() })));
        repr.push((label("repr", "align 0"), repr_answer(ReprAttrs { align: Some(0), ..ReprAttrs::default() })));
        repr.push((label("repr", "soa"), repr_answer(ReprAttrs { soa: true, ..ReprAttrs::default() })));
        repr.push((label("repr", "wire v1"), repr_answer(ReprAttrs { wire_version: Some(1), ..ReprAttrs::default() })));
        repr.push((label("repr", "wire v2"), repr_answer(ReprAttrs { wire_version: Some(2), ..ReprAttrs::default() })));
        by_kind.push((ReadKind::Repr, repr));

        let empty = Adt { kind: blaze_typeck::AdtKind::Struct, generics: 0, variants: &[], fields: &[], types: PTys::EMPTY };
        let adt = std::vec![
            (label("adt", "none"), crate::must_ok(adt_answer(None, alloc), "none digests")),
            (label("adt", "struct"), crate::must_ok(adt_answer(Some(empty), alloc), "an adt digests")),
            (label("adt", "enum"), crate::must_ok(adt_answer(Some(Adt { kind: blaze_typeck::AdtKind::Enum, ..empty }), alloc), "an adt digests")),
            (label("adt", "generic"), crate::must_ok(adt_answer(Some(Adt { generics: 1, ..empty }), alloc), "an adt digests")),
        ];
        by_kind.push((ReadKind::Adt, adt));

        let record = |allocs: &[(&[u8], u8)]| {
            let mut all = Vec::new_in(Global);
            for &(bytes, align) in allocs {
                let mut b = Vec::new_in(Global);
                b.extend_from_slice(bytes);
                all.push(blaze_build::data::DataAlloc { bytes: b, align, mutable: false, relocs: Vec::new_in(Global) });
            }
            DataRecord { allocs: all }
        };
        let (none, a): (&[u8], &[u8]) = (b"", b"a");
        let shapes: [&[(&[u8], u8)]; 5] = [&[], &[(none, 0)], &[(a, 0)], &[(a, 1)], &[(none, 0), (a, 0)]];
        let mut data = std::vec![(label("const", "none"), data_answer(ReadKind::Const, None))];
        for (i, shape) in shapes.iter().enumerate() {
            data.push((label("const", i), data_answer(ReadKind::Const, Some(&record(shape)))));
        }
        by_kind.push((ReadKind::Const, data));

        for &(kind, ref answers) in &by_kind {
            assert!(twins(answers).is_none(), "{kind:?}: {:?} digest alike", twins(answers));
        }
        // One value under two kinds: apart.
        assert_ne!(answer(ReadKind::Nounwind, &None::<bool>), answer(ReadKind::CVariadic, &None::<u32>));
        assert_ne!(answer(ReadKind::ForeignFn, &Some("a")), answer(ReadKind::ForeignStatic, &Some("a")));

        // The plant: track_caller with every refusal read as `None` (before 28ea1c9b2e).
        let planted = |answer: &Result<Option<bool>, BuildError>| match answer {
            Err(BuildError::Select(ResolveError::Missing(_))) => track_caller_answer(answer, ItemKey(5)),
            Err(_) => track_caller_answer(&Ok(None), ItemKey(5)),
            Ok(_) => track_caller_answer(answer, ItemKey(5)),
        };
        let mut caught = std::vec![(label("planted", "none"), crate::must_ok(planted(&Ok(None)), "an answer"))];
        caught.push((label("planted", "refused"), crate::must_ok(planted(&Err(BuildError::Malformed { what: "test" })), "an answer")));
        assert!(twins(&caught).is_some(), "the oracle must catch a refusal read as none");
        let rows: usize = by_kind.iter().map(|(_, a)| a.len()).sum();
        std::println!("code reads: {rows} answers over {} kinds apart; the planted conflation caught", by_kind.len());
    }

    /// The bytes of the answers are what the spec says: a fixed answer's digest, pinned. A change
    /// here is a change of every read list, so it bumps [`ANSWER`]'s version in the same commit.
    #[test]
    fn answer_bytes_are_pinned() {
        let mut buf = [0u8; 64];
        let mut tape = blaze_ids::key::Tape::new(&mut buf);
        tape.field(KIND, &ReadKind::TrackCaller).field(VALUE, &Read::<bool, Refused>::Refused(Refused::Build));
        let bytes = tape.bytes().ok().map(<[u8]>::to_vec);
        // Field 1: kind 15 as a u8 part; field 2: refused, tag 6.
        assert_eq!(bytes.as_deref(), Some(&[0x01, 0x00, 0x02, 15, 0x02, 0x00, 0x3A, 6][..]));
        let want = bytes.map(|b| ContentId::of_domain(&ANSWER, &b));
        assert_eq!(Some(crate::must_ok(track_caller_answer(&Err(BuildError::Malformed { what: "test" }), ItemKey(5)), "an answer")), want);
    }
}
