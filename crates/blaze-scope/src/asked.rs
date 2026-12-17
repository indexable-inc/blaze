//! A solve's read list at question grain (per-crate-entry.md, "Runner nineteen", THE RULE): each
//! question one crate's solve asked of another crate's records, with its answer's digest. A kept
//! solve stays valid when every crate it was handed has the same exports digest (nothing asked
//! then), or else when each question of a crate whose digest moved gets the same answer from
//! today's record: a new public name nobody looked up moves no answer.
//!
//! The record (integers little-endian): `BZRL`, version u32, the asking crate's key; handed
//! crates (u32 count; each: key, exports digest), sorted by key; questions (u32 count; each:
//! kind u8, namespace u8, two zero bytes, name length u32, module key, answer digest, name
//! bytes), sorted by (kind, module, namespace, name, answer), no repeats. Its bytes are a
//! function of the questions asked, never of the order a worker asked them in.
//!
//! An answer's digest (since version 2) is canonical: [`ANSWER`]'s hasher fed the answer's fields in
//! declaration order, a tag byte first for every choice (the question's kind, each enum's
//! variant, `Option`'s none or some), each string length-prefixed, each key its 32 bytes, and a
//! crate's `reaches` as a sorted set. Never the answer's `Debug` text (version 1): how a type
//! prints is no stable form, and the text cost a buffer per question.

use core::ptr;
use core::sync::atomic::{AtomicPtr, Ordering};

use blaze_hash::HashMap;
use blaze_id::{ContentId, CrateItemKey, ItemKey};
use blaze_ids::{Domain, Hasher};
use blaze_own::cap::Vec;
use blaze_own::{Alloc, Bump};
use blaze_surface::{Binding, BindingState, Def, DefKind, Edition, Namespace, Visibility};

use crate::crate_scope::Dep;
use crate::guarded::{GuardedVec, dedup_sorted, guard};
use crate::scope_record::Reaches;
use crate::read::{NameAnswer, Read};
use crate::resolve::{Built, DepFailure};
use crate::sync_shim::ReadLock;
use crate::task::{Held, Lack, MacroBody, MacroSrc, Own, Records, answer};

const MAGIC: [u8; 4] = *b"BZRL";
/// 3: an incomplete walk cannot replay as a miss, even on the unchanged-exports fast path.
const VERSION: u32 = 3;
/// Tag and namespace with padding, name length, module key and answer digest.
const QUESTION_BYTES: usize = 4 + 4 + 32 + 32;
/// The domain every answer digest is hashed in; its context key is derived once.
static ANSWER: Domain = Domain::new("blaze-scope question answer 2");

/// What a question asks of another crate's records.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Kind {
    /// `Read::Name`: a module's (or enum's) own binding of a name, or none.
    Name = 0,
    /// `Read::Globs`: a module's glob edges and chain.
    Globs = 1,
    /// `Read::TextualEntry`: the macros visible at a module's `mod` line.
    TextualEntry = 2,
    /// `Read::TextualOut`: what a `#[macro_use]` on a module carries out.
    TextualOut = 3,
    /// A macro's source (subtag 0) or its persisted effect (subtag 1).
    Macro = 4,
    /// A name looked up through globs ([`Built::lookup`]): the std prelude's path.
    Lookup = 5,
    /// Whether a glob source may bind a name (the record writer's `may_shadow`).
    Shadow = 6,
    /// A handed crate's facts: key, root, name, edition, proc key, what it reaches.
    Crate = 7,
}

impl Kind {
    const ALL: [Kind; 8] = [Kind::Name, Kind::Globs, Kind::TextualEntry, Kind::TextualOut, Kind::Macro, Kind::Lookup, Kind::Shadow, Kind::Crate];
}

/// One question and its answer's digest.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub(crate) struct Question<'a> {
    kind: Kind,
    module: ItemKey,
    ns: u8,
    name: &'a str,
    answer: ContentId,
}

impl<'a> Question<'a> {
    /// A macro's body can stay fixed while a helper it calls changes effect.
    /// Macro questions have no namespace, so that byte selects the field read.
    pub(crate) fn macro_effect(def: ItemKey, effect: Option<blaze_zir::nested::MacroEffect>) -> Question<'a> {
        let mut h = answer_hasher(Kind::Macro);
        // The first byte of a source digest is 0 or 1. Effects occupy 0..=3.
        h.update(&[2, effect.map_or(4, crate::macro_effect::encode_effect)]);
        Question { kind: Kind::Macro, module: def, ns: 1, name: "", answer: h.finish() }
    }

    /// Direct own-binding hit in `module`'s binding table (no glob edge walked): recorded as
    /// [`Kind::Name`] so both `BZRL` replay and per-symbol dependency summaries depend ONLY on
    /// `(module, ns, name)` and never widen to a module-wide/glob read.
    pub(crate) fn direct_name(module: ItemKey, ns: Namespace, name: &'a str, binding: Binding) -> Question<'a> {
        Question { kind: Kind::Name, module, ns: ns.byte(), name, answer: name_digest(&NameAnswer::from(Some(binding))) }
    }

    pub(crate) fn lookup(module: ItemKey, ns: Namespace, name: &'a str, found: Result<Option<Binding>, DepFailure>) -> Question<'a> {
        Question { kind: Kind::Lookup, module, ns: ns.byte(), name, answer: lookup_digest(found) }
    }

    pub(crate) fn shadow(module: ItemKey, ns: Namespace, name: &'a str, may: bool) -> Question<'a> {
        Question { kind: Kind::Shadow, module, ns: ns.byte(), name, answer: shadow_digest(may) }
    }

    pub(crate) fn krate(dep: Dep<'_>, alloc: Alloc<'_>) -> Question<'a> {
        Question { kind: Kind::Crate, module: dep.root(), ns: 0, name: "", answer: crate_digest(dep, alloc) }
    }
}

/// The planted bugs of the read list's property test (tests/asked.rs): a kind of question left
/// out of the list. Set on the test's thread (its solves run serially on it).
#[cfg(test)]
pub(crate) mod plant {
    use core::cell::Cell;

    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub(crate) enum Plant {
        None,
        /// A named read that found a binding is not noted.
        ForgetFound,
        /// A named read that found nothing is not noted.
        ForgetFailed,
        /// A binding reached through a glob is not noted.
        ForgetGlobs,
    }

    std::thread_local! {
        pub(crate) static PLANT: Cell<Plant> = const { Cell::new(Plant::None) };
    }
}

/// One question in [`Asked`]'s list, in the solve's arena.
struct AskedNode<'a> {
    question: Question<'a>,
    next: *mut AskedNode<'a>,
}

/// The questions one solve asks, from every worker of its fill: a push-only list with no lock.
/// A worker writes its node in the arena, then publishes it with one compare-exchange on the
/// head; nothing is ever removed while workers push, so the head can only grow (no ABA). The
/// order of the list is the order of the exchanges, which is a worker's: the record boundary
/// ([`encode`]) sorts and dedups it, so the bytes are a function of the questions alone.
/// Keep the arena's auto traits. Only the solver's parallel capability permits worker use.
pub(crate) struct Asked<'a> {
    head: AtomicPtr<AskedNode<'a>>,
    alloc: Bump<'a>,
    macros: ReadLock<HashMap<ItemKey, ContentId, Alloc<'a>>>,
}

impl<'a> Asked<'a> {
    pub(crate) fn new_in(alloc: Bump<'a>) -> Asked<'a> {
        Asked {
            head: AtomicPtr::new(ptr::null_mut()),
            alloc,
            macros: ReadLock::new("names.asked.macros", HashMap::new_in(alloc.alloc())),
        }
    }

    /// Dependency records are immutable for this solve, including absent definitions.
    /// Publish one question per key, just as `encode` would after sorting and deduplication.
    pub(crate) fn ask_macro(&self, key: ItemKey, src: Option<MacroSrc<'_>>) -> ContentId {
        if let Some(&digest) = self.macros.read().get(&key) {
            return digest;
        }
        *self.macros.write().entry(key).or_insert_with(|| {
            let answer = macro_digest(src);
            self.push(Question { kind: Kind::Macro, module: key, ns: 0, name: "", answer });
            answer
        })
    }

    pub(crate) fn push(&self, question: Question<'a>) {
        let node = self.alloc.alloc_val(AskedNode { question, next: ptr::null_mut() });
        let mut head = self.head.load(Ordering::Acquire);
        loop {
            // Only a successful exchange publishes the node. Never touch it again then.
            node.next = head;
            match self.head.compare_exchange_weak(head, ptr::from_mut(node), Ordering::Release, Ordering::Acquire) {
                Ok(_) => return,
                Err(now) => head = now,
            }
        }
    }

    /// Every question pushed, in no particular order ([`encode`] sorts them).
    pub(crate) fn take(self) -> GuardedVec<'a, Question<'a>> {
        let mut out = GuardedVec::new_in(self.alloc.alloc());
        let mut at = self.head.into_inner();
        while !at.is_null() {
            // SAFETY: every non-null pointer in the list is a published node of the arena `'a`,
            // written before its `Release` publish. The arena keeps each node aligned and live
            // without reuse, and consuming `self` requires all worker borrows to have ended.
            let node = unsafe { &*at };
            out.push(node.question);
            at = node.next;
        }
        out
    }
}

// ---------------------------------------------------------------------------------------------
// Answer digests: each answer's fields fed to [`ANSWER`]'s hasher in declaration order, a tag
// byte before every choice, strings length-prefixed, keys as their 32 bytes. Every digest
// starts with its question's kind byte. No buffer: nothing is allocated per question.

/// A hasher in [`ANSWER`] with the question's kind byte fed.
fn answer_hasher(kind: Kind) -> Hasher {
    let mut h = Hasher::of(&ANSWER);
    h.update(&[kind as u8]);
    h
}

/// A binding's target: its key, then its kind's tag (a macro's shapes after its tag).
fn feed_def(h: &mut Hasher, def: Def) {
    h.id(&def.key.0);
    match def.kind {
        DefKind::Module => h.update(&[0]),
        DefKind::Enum => h.update(&[1]),
        DefKind::Trait => h.update(&[2]),
        DefKind::Macro(shapes) => h.update(&[3, shapes.byte()]),
        DefKind::Other => h.update(&[4]),
    };
}

/// A visibility: its tag, then the crate or module it names.
fn feed_vis(h: &mut Hasher, vis: Visibility) {
    match vis {
        Visibility::Public => h.update(&[0]),
        Visibility::Crate(krate) => h.update(&[1]).id(&krate.0),
        Visibility::Restricted(module) => h.update(&[2]).id(&module.0),
    };
}

/// A binding's state: its tag, then an ambiguity's kind.
fn feed_state(h: &mut Hasher, state: BindingState) {
    match state {
        BindingState::Determined => h.update(&[0]),
        BindingState::Ambiguous(kind) => h.update(&[1, kind.byte()]),
    };
}

/// The digest of a [`Kind::Name`] answer: none, or the binding's def, vis, state and origin.
pub(crate) fn name_digest(answer: &NameAnswer) -> ContentId {
    let mut h = answer_hasher(Kind::Name);
    match *answer {
        NameAnswer::Absent => {
            h.update(&[0]);
        }
        NameAnswer::Found { def, vis, state, origin } => {
            h.update(&[1]);
            feed_def(&mut h, def);
            feed_vis(&mut h, vis);
            feed_state(&mut h, state);
            h.update(&[origin.byte()]);
        }
    }
    h.finish()
}

/// A completed miss, every field of the binding found, or why the walk stopped.
pub(crate) fn lookup_digest(found: Result<Option<Binding>, DepFailure>) -> ContentId {
    let mut h = answer_hasher(Kind::Lookup);
    match found {
        Ok(None) => {
            h.update(&[0]);
        }
        Ok(Some(Binding { def, vis, origin, expansion, state })) => {
            h.update(&[1]);
            feed_def(&mut h, def);
            feed_vis(&mut h, vis);
            h.update(&[origin.byte()]).update(&expansion.to_le_bytes());
            feed_state(&mut h, state);
        }
        Err(DepFailure::NotRead(module)) => {
            h.update(&[2]).id(&module.0);
        }
        Err(DepFailure::Refused { module, call, why }) => {
            let reason = match why {
                blaze_surface::RefusedWhy::BuildScriptOutputs => 0,
                blaze_surface::RefusedWhy::UnknownEnv => 1,
                blaze_surface::RefusedWhy::Expansion => 2,
            };
            h.update(&[3, reason]).id(&module.0).id(&call.0);
        }
        Err(DepFailure::Unbounded) => {
            h.update(&[4]);
        }
    }
    h.finish()
}

/// The digest of a [`Kind::Macro`] answer: none, or the macro's name, body (its variant's tag,
/// then its fields), module, `export`, `local_inner`, and `dollar_crate` override.
pub(crate) fn macro_digest(src: Option<MacroSrc<'_>>) -> ContentId {
    let mut h = answer_hasher(Kind::Macro);
    match src {
        None => {
            h.update(&[0]);
        }
        Some(MacroSrc { name, body, module, export, local_inner, dollar_crate }) => {
            h.update(&[1]).part(name.as_bytes());
            match body {
                MacroBody::Rules(text) => h.update(&[0]).part(text.as_bytes()),
                MacroBody::Macro2 { params, body } => h.update(&[1]).opt_part(params).part(body.as_bytes()),
                MacroBody::BuiltinFn(name) => h.update(&[2]).part(name.as_bytes()),
                MacroBody::BuiltinOther(shape) => h.update(&[3, shape.byte()]),
                MacroBody::Proc { kind, helpers } => h.update(&[4, kind.byte()]).part(helpers.as_bytes()),
                MacroBody::BuiltinDerive { helpers } => h.update(&[5]).part(helpers.as_bytes()),
            };
            h.id(&module.0).update(&[u8::from(export), u8::from(local_inner)]);
            match dollar_crate {
                None => {
                    h.update(&[0]);
                }
                Some(krate) => {
                    h.update(&[1]).id(&krate.0);
                }
            }
        }
    }
    h.finish()
}

/// The digest of a [`Kind::Shadow`] answer.
pub(crate) fn shadow_digest(may: bool) -> ContentId {
    let mut h = answer_hasher(Kind::Shadow);
    h.update(&[u8::from(may)]);
    h.finish()
}

/// A handed crate's facts, what a [`Kind::Crate`] question is answered.
#[derive(Clone, Copy)]
pub(crate) struct CrateFacts<'a> {
    pub(crate) key: CrateItemKey,
    pub(crate) root: ItemKey,
    pub(crate) name: &'a str,
    pub(crate) edition: Edition,
    pub(crate) proc_key: Option<CrateItemKey>,
    /// A set: digested sorted and once each, whatever order it is held in.
    pub(crate) reaches: Reaches<'a>,
}

/// The digest of a [`Kind::Crate`] answer: key, root, name, edition, proc key, then `reaches`
/// as a sorted set (count, keys). A record holds `reaches` sorted, so `alloc` is used only for
/// a list held in another order.
pub(crate) fn facts_digest(facts: CrateFacts<'_>, alloc: Alloc<'_>) -> ContentId {
    let CrateFacts { key, root, name, edition, proc_key, reaches } = facts;
    let mut h = answer_hasher(Kind::Crate);
    h.id(&key.0).id(&root.0).part(name.as_bytes()).update(&[edition.byte()]);
    match proc_key {
        None => h.update(&[0]),
        Some(k) => h.update(&[1]).id(&k.0),
    };
    let feed = |h: &mut Hasher, keys: Reaches<'_>| {
        // Preserve the record digest for all encodable counts. A larger in-memory
        // set has an eight-byte prefix, distinct modulo the 32-byte key width.
        match u32::try_from(keys.len()) {
            Ok(n) => h.update(&n.to_le_bytes()),
            Err(_) => h.update(&keys.len().to_le_bytes()),
        };
        for k in keys.iter() {
            h.id(&k.0);
        }
    };
    if (1..reaches.len()).all(|i| reaches.get(i - 1) < reaches.get(i)) {
        feed(&mut h, reaches);
    } else {
        with alloc = alloc {
            let mut set = guard(Vec::with_capacity(reaches.len()), alloc);
            set.0.extend_from_iter(reaches.iter());
            set.0.sort_unstable();
            dedup_sorted(&mut set.0);
            feed(&mut h, Reaches::Keys(set.0.as_slice()));
        }
    }
    h.finish()
}

fn own_digest(own: Own) -> ContentId {
    match own {
        Own::Name(answer) => name_digest(&answer),
        Own::Digest(digest) => digest,
    }
}

fn crate_digest(dep: Dep<'_>, alloc: Alloc<'_>) -> ContentId {
    let facts = CrateFacts { key: dep.key(), root: dep.root(), name: dep.name(), edition: dep.edition(), proc_key: dep.proc_key(), reaches: dep.reaches() };
    facts_digest(facts, alloc)
}

/// Encodes a read-list record containing only `handed` dependency exports digests (no granular
/// questions), used when a crate's validity depends strictly on its exact dependency exports.
/// Returns no bytes if the record cannot fit. Even a valid empty list has a header.
pub fn encode_handed<'b>(here: CrateItemKey, handed: &[(CrateItemKey, ContentId)], alloc: Alloc<'b>) -> GuardedVec<'b, u8> {
    encode(here, handed, &[], alloc)
}

/// The read list record of a solve of `here`: `handed`, each crate whose exports record it was
/// given with that record's digest, and the questions it asked.
pub(crate) fn encode<'b>(here: CrateItemKey, handed: &[(CrateItemKey, ContentId)], asked: &[Question<'_>], alloc: Alloc<'b>) -> GuardedVec<'b, u8> {
    with alloc = alloc {
        encode_in(here, handed, asked)
    }
}

fn encode_in<'b>(here: CrateItemKey, handed: &[(CrateItemKey, ContentId)], asked: &[Question<'_>]) -> GuardedVec<'b, u8> using alloc: Alloc<'b> {
    let mut handed = guard(Vec::from_slice(handed), alloc);
    handed.0.sort_unstable();
    dedup_sorted(&mut handed.0);
    let handed = handed.0.as_slice();
    let mut asked = guard(Vec::from_slice(asked), alloc);
    asked.0.sort_unstable();
    dedup_sorted(&mut asked.0);
    let asked = asked.0.as_slice();
    // Refuse the whole record before writing a header. A truncated question list
    // could otherwise be accepted by the unchanged-exports fast path.
    let Some((n_handed, n_asked, size)) = record_size(handed.len(), asked.len(), asked.iter().map(|q| q.name.len())) else {
        return GuardedVec::new_in(alloc);
    };
    let mut out = GuardedVec::with_capacity_in(size, alloc);
    out.extend_from_slice(&MAGIC);
    out.extend_from_slice(&VERSION.to_le_bytes());
    out.extend_from_slice(&here.0.0);
    out.extend_from_slice(&n_handed.to_le_bytes());
    for (key, digest) in handed.iter() {
        out.extend_from_slice(&key.0.0);
        out.extend_from_slice(&digest.0);
    }
    out.extend_from_slice(&n_asked.to_le_bytes());
    for q in asked.iter() {
        out.extend_from_slice(&[q.kind as u8, q.ns, 0, 0]);
        let Ok(len) = u32::try_from(q.name.len()) else { return GuardedVec::new_in(alloc) };
        out.extend_from_slice(&len.to_le_bytes());
        out.extend_from_slice(&q.module.0.0);
        out.extend_from_slice(&q.answer.0);
        out.extend_from_slice(q.name.as_bytes());
    }
    out
}

fn record_size(handed: usize, asked: usize, names: impl Iterator<Item = usize>) -> Option<(u32, u32, usize)> {
    let (Ok(n_handed), Ok(n_asked)) = (u32::try_from(handed), u32::try_from(asked)) else { return None };
    let mut size = 48usize.checked_add(handed.checked_mul(64)?)?.checked_add(asked.checked_mul(QUESTION_BYTES)?)?;
    for len in names {
        if u32::try_from(len).is_err() {
            return None;
        }
        size = size.checked_add(len)?;
    }
    isize::try_from(size).is_ok().then_some((n_handed, n_asked, size))
}

/// Why a read list record was not read.
#[derive(Debug)]
pub enum ReadListError {
    /// Not `BZRL` and this version.
    NotThisRecord,
    /// A field ran past the end: what it was.
    Short(&'static str),
    /// A byte that is no question kind or namespace, at this offset.
    BadByte { at: usize, what: &'static str },
    /// A name that is not UTF-8, at this offset.
    NotUtf8 { at: usize },
    /// A question of another crate's finished record had no answer: the `kind` of question about
    /// `module`, and why ([`Lack`]: a handed crate's module never waits, so a `Wait` here is a
    /// record that lost a module, and `TooDeep` a parent chain past the limit). Never read as a
    /// moved answer: that would redo the solve and hide the record's fault.
    Unanswered { kind: Kind, module: ItemKey, lack: Lack },
}

/// Why a kept solve does not hold today.
#[derive(Debug)]
pub enum Stale<'s> {
    /// It was handed a crate not in this call.
    NotInGraph(CrateItemKey),
    /// It was handed a crate whose exports record is not written yet in this call.
    NotWritten(CrateItemKey),
    /// A question of crate `krate` gets another answer: what it asked.
    Answer { krate: usize, kind: Kind, module: ItemKey, name: &'s str },
}

/// A handed crate as this call has it: its index, exports digest and record (read in place).
pub(crate) type Now<'a> = (usize, ContentId, Dep<'a>);

struct Bytes<'s> {
    bytes: &'s [u8],
    at: usize,
}

impl<'s> Bytes<'s> {
    fn take(&mut self, n: usize, what: &'static str) -> Result<&'s [u8], ReadListError> {
        let end = self.at.checked_add(n).ok_or(ReadListError::Short(what))?;
        let part = self.bytes.get(self.at..end).ok_or(ReadListError::Short(what))?;
        self.at = end;
        Ok(part)
    }

    fn u32(&mut self, what: &'static str) -> Result<usize, ReadListError> {
        let b = self.take(4, what)?;
        Ok(u32::from_le_bytes([b[0], b[1], b[2], b[3]]) as usize)
    }

    fn id(&mut self, what: &'static str) -> Result<ContentId, ReadListError> {
        let mut out = [0u8; 32];
        out.copy_from_slice(self.take(32, what)?);
        Ok(ContentId(out))
    }
}

/// Whether the read list `bytes` holds against this call's records (`now`, by crate key):
/// `None` when it holds. A crate whose exports digest is the one it was handed costs nothing
/// more; each question of a crate whose digest moved is answered again from its record.
pub(crate) fn check<'a>(bytes: &'a [u8], now: &dyn Fn(CrateItemKey) -> Option<Option<Now<'a>>>, alloc: Alloc<'a>) -> Result<Option<Stale<'a>>, ReadListError> {
    let mut r = Bytes { bytes, at: 0 };
    if r.take(4, "the magic")? != MAGIC {
        return Err(ReadListError::NotThisRecord);
    }
    let version = r.u32("the version")?;
    if version != 2 && version != VERSION as usize {
        return Err(ReadListError::NotThisRecord);
    }
    let here = CrateItemKey(r.id("the crate's key")?);
    let n = r.u32("the handed count")?;
    // Each handed crate needs a 32-byte key and a 32-byte exports digest.
    // Bound the count before reserving, without multiplying an untrusted u32.
    if n > (bytes.len() - r.at) / 64 {
        return Err(ReadListError::Short("the handed crates"));
    }
    let mut slots: GuardedVec<'a, Option<Dep<'a>>> = GuardedVec::with_capacity_in(n, alloc);
    let mut index = GuardedVec::with_capacity_in(n, alloc);
    let mut by_prefix = HashMap::new_in(alloc);
    let mut moved = GuardedVec::new_in(alloc);
    for _ in 0..n {
        let key = CrateItemKey(r.id("a handed crate's key")?);
        let was = r.id("a handed crate's digest")?;
        let Some(found) = now(key) else { return Ok(Some(Stale::NotInGraph(key))) };
        let Some((g, digest, record)) = found else { return Ok(Some(Stale::NotWritten(key))) };
        by_prefix.insert(key.prefix(), slots.len());
        slots.push(Some(record));
        index.push(g);
        if digest != was {
            moved.push(key.prefix());
        }
    }
    let n = r.u32("the question count")?;
    if n > (bytes.len() - r.at) / QUESTION_BYTES {
        return Err(ReadListError::Short("the questions"));
    }
    // Version 2 has the same layout but used the miss tag for a failed Lookup.
    // Replay those questions once even if every handed digest stayed the same.
    if moved.is_empty() && version == VERSION as usize {
        return Ok(None);
    }
    let built = Built { crates: &slots, by_prefix: &by_prefix, asked: None };
    let check = Check { built: &built, alloc };
    for _ in 0..n {
        let at = r.at;
        let head = r.take(4, "a question's kind")?;
        let kind = *Kind::ALL.get(head[0] as usize).ok_or(ReadListError::BadByte { at, what: "a byte that is no question kind" })?;
        let ns_at = at + 1;
        let ns_byte = head[1];
        let len = r.u32("a question's name length")?;
        let module = ItemKey(r.id("a question's module")?);
        let was = r.id("a question's answer")?;
        let at = r.at;
        let name = core::str::from_utf8(r.take(len, "a question's name")?).map_err(|_| ReadListError::NotUtf8 { at })?;
        let prefix = module.crate_prefix();
        // Only a crate whose exports moved can answer otherwise; a lookup walks globs into any.
        if kind != Kind::Lookup && !moved.contains(&prefix) {
            continue;
        }
        let ns = || Namespace::from_byte(ns_byte).ok_or(ReadListError::BadByte { at: ns_at, what: "a byte that is no namespace" });
        let answer = match kind {
            Kind::Name => Some(own_digest(check.answer(kind, Read::Name { module, ns: ns()?, name }, here)?)),
            Kind::Globs => Some(own_digest(check.answer(kind, Read::Globs { module }, here)?)),
            Kind::TextualEntry => Some(own_digest(check.answer(kind, Read::TextualEntry { module }, here)?)),
            Kind::TextualOut => Some(own_digest(check.answer(kind, Read::TextualOut { module }, here)?)),
            Kind::Macro => match ns_byte {
                0 => Some(macro_digest(built.of(module).and_then(|d| d.macro_of(module)))),
                1 => Some(Question::macro_effect(module, built.of(module).and_then(|d| d.macro_effect(module))).answer),
                _ => return Err(ReadListError::BadByte { at: ns_at, what: "unknown macro question" }),
            },
            Kind::Lookup => Some(lookup_digest(built.lookup(module, ns()?, name, alloc))),
            Kind::Shadow => Some(Question::shadow(module, ns()?, name, crate::crate_scope::dep_may_shadow(&built, module, ns()?, name)).answer),
            Kind::Crate => built.of(module).map(|d| crate_digest(d, alloc)),
        };
        if answer != Some(was) {
            let g = by_prefix.get(&prefix).map_or(usize::MAX, |&p| index[p]);
            return Ok(Some(Stale::Answer { krate: g, kind, module, name }));
        }
    }
    Ok(None)
}

/// The records a question is answered from again: the handed crates only, as the solve had them.
struct Check<'q, 'r, 'a> {
    built: &'q Built<'r, 'a>,
    alloc: Alloc<'a>,
}

impl<'a> Check<'_, '_, 'a> {
    /// What today's records answer `read` (a question of `kind`); a read with no answer is
    /// [`ReadListError::Unanswered`], never an answer that moved.
    fn answer(&self, kind: Kind, read: Read<&'a str>, here: CrateItemKey) -> Result<Own, ReadListError> {
        match answer(read, self, here, self.alloc) {
            Ok(own) => Ok(own),
            Err(lack) => Err(ReadListError::Unanswered { kind, module: read.module(), lack }),
        }
    }
}

impl<'a> Records<&'a str> for Check<'_, '_, 'a> {
    fn held(&self, key: ItemKey) -> Held<'_, &'a str> {
        let Some(other) = self.built.of(key) else { return Held::Unknown };
        if let Some(scope) = other.scope(key) {
            return Held::Scope { scope, krate: other.key(), chain: other.chain(key) };
        }
        if let Some(v) = other.enum_of(key) {
            return Held::Variants { variants: GuardedVec::from_iter_in(v.iter(), self.alloc), krate: other.key() };
        }
        Held::Failed { krate: other.key(), chain: None }
    }

    fn parent(&self, _: ItemKey) -> Option<Option<ItemKey>> {
        None
    }
}

/// Summary of a solve's questions against one dependency module (or crate-wide surface when
/// `module` is `None`, covering [`Kind::Macro`] / [`Kind::Crate`]).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct DepModuleRead {
    /// First 8 bytes of the dependency crate's [`CrateItemKey`].
    pub crate_prefix: [u8; 8],
    /// Specific dependency module (or enum) queried (`Some(module)`), or `None` for crate-wide
    /// questions (`Kind::Macro` / `Kind::Crate`) that must subscribe to crate-level `EXPORTS`.
    pub module: Option<ItemKey>,
    /// `true` if a structural question (`Globs`, `TextualEntry`, `TextualOut`, `Lookup`, `Macro`,
    /// `Crate`) was asked, requiring unconditional wake (`bloom == u128::MAX`).
    pub structural: bool,
    /// 128-bit Bloom mask over `(ns, ident)` queried on this module (`u128::MAX` when `structural`).
    pub bloom: u128,
}

/// Summarizes a solve's recorded [`Question`]s into per-`(crate_prefix, module)` [`DepModuleRead`]
/// entries, sorted deterministically by `(crate_prefix, module)`.
pub(crate) fn summarize_dep_reads<'b>(questions: &[Question<'_>], alloc: Alloc<'b>) -> GuardedVec<'b, DepModuleRead> {
    let mut raw = GuardedVec::with_capacity_in(questions.len(), alloc);
    for q in questions.iter() {
        let crate_prefix = q.module.crate_prefix();
        let entry = match q.kind {
            Kind::Name | Kind::Shadow => match Namespace::from_byte(q.ns) {
                Some(ns) => DepModuleRead {
                    crate_prefix,
                    module: Some(q.module),
                    structural: false,
                    bloom: crate::scope_record::name_bloom_bits(ns, q.name),
                },
                None => DepModuleRead {
                    crate_prefix,
                    module: Some(q.module),
                    structural: true,
                    bloom: u128::MAX,
                },
            },
            Kind::Globs | Kind::TextualEntry | Kind::TextualOut | Kind::Lookup => DepModuleRead {
                crate_prefix,
                module: Some(q.module),
                structural: true,
                bloom: u128::MAX,
            },
            Kind::Macro | Kind::Crate => DepModuleRead {
                crate_prefix,
                module: None,
                structural: true,
                bloom: u128::MAX,
            },
        };
        raw.push(entry);
    }
    raw.sort_unstable_by(|a, b| (a.crate_prefix, a.module).cmp(&(b.crate_prefix, b.module)));
    // Merge each sorted run into its first row without allocating a second table.
    let mut kept = 0usize;
    for read in 0..raw.len() {
        let item = raw[read];
        if kept != 0 {
            let last = &mut raw[kept - 1];
            if last.crate_prefix == item.crate_prefix && last.module == item.module {
                last.structural |= item.structural;
                last.bloom = if last.structural { u128::MAX } else { last.bloom | item.bloom };
                continue;
            }
        }
        if kept != read {
            raw[kept] = item;
        }
        kept += 1;
    }
    raw.truncate(kept);
    raw
}

/// Exact per-symbol / per-module / per-macro / crate-facts dependency read summary derived from a
/// solve's [`Question`] list.
///
/// Unlike [`DepModuleRead`], this separates crate-header/reach facts ([`DepExportRead::CrateFacts`])
/// and exact per-symbol binding lookups ([`DepExportRead::Symbol`]) from structural module/glob
/// reads ([`DepExportRead::Module`]) so callers can subscribe directly to per-symbol
/// [`crate::names_cells::NameCell::Binding`] cells without widening explicit imports to
/// crate-level `EXPORTS` or lossy Bloom filters.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum DepExportRead {
    /// Explicit per-symbol lookup (`Kind::Name` / `Kind::Shadow`) in `module`: maps directly to
    /// `NameCell::Binding { module, name }`.
    Symbol { crate_prefix: [u8; 8], module: ItemKey, name: crate::cell_key::CellKey },
    /// Structural module/glob/textual read (`Kind::Globs`, `Kind::Lookup`, `Kind::TextualEntry`,
    /// `Kind::TextualOut`) on `module`.
    Module { crate_prefix: [u8; 8], module: ItemKey },
    /// Macro definition source or effect read (`Kind::Macro`) for `def`.
    Macro { crate_prefix: [u8; 8], def: ItemKey },
    /// Handed crate header/reach facts (`Kind::Crate`) for `crate_prefix`.
    CrateFacts { crate_prefix: [u8; 8] },
}

/// Summarizes a solve's recorded [`Question`]s into sorted, deduplicated [`DepExportRead`] entries
/// (Rule 25 deterministic order).
pub(crate) fn summarize_export_reads<'b>(questions: &[Question<'_>], alloc: Alloc<'b>) -> GuardedVec<'b, DepExportRead> {
    let mut out = GuardedVec::with_capacity_in(questions.len(), alloc);
    for q in questions.iter() {
        let crate_prefix = q.module.crate_prefix();
        let entry = match q.kind {
            Kind::Name | Kind::Shadow => match Namespace::from_byte(q.ns) {
                Some(ns) => DepExportRead::Symbol {
                    crate_prefix,
                    module: q.module,
                    name: crate::cell_key::cell_key(ns, q.name),
                },
                None => DepExportRead::Module { crate_prefix, module: q.module },
            },
            Kind::Globs | Kind::TextualEntry | Kind::TextualOut | Kind::Lookup => {
                DepExportRead::Module { crate_prefix, module: q.module }
            }
            Kind::Macro => DepExportRead::Macro { crate_prefix, def: q.module },
            Kind::Crate => DepExportRead::CrateFacts { crate_prefix },
        };
        out.push(entry);
    }
    out.sort_unstable();
    out.dedup();
    out
}

/// Appends the 8-byte crate prefix of every non-`Kind::Crate` dependency question in `questions`
/// (excluding `own` and zero prefixes) into `out`.
///
/// `Kind::Crate` is recorded up front for every linked dependency in `slots` (including unused
/// ones), whereas `Name`/`Globs`/`TextualEntry`/`TextualOut`/`Macro`/`Lookup`/`Shadow` are only
/// recorded when the crate's resolver actually queries an item, module, glob, or macro in that
/// dependency.
pub(crate) fn collect_semantic_dep_prefixes(
    questions: &[Question<'_>],
    own: [u8; 8],
    out: &mut GuardedVec<'_, [u8; 8]>,
) {
    for q in questions.iter() {
        if matches!(q.kind, Kind::Crate) {
            continue;
        }
        let p = q.module.crate_prefix();
        if p != own && p != [0u8; 8] {
            out.push(p);
        }
    }
}

#[cfg(test)]
mod dep_read_tests {
    use super::*;

    fn key(prefix: u8, id: u8) -> ItemKey {
        let mut bytes = [0u8; 32];
        bytes[0] = prefix;
        bytes[16] = id;
        ItemKey(ContentId(bytes))
    }

    #[test]
    fn replay_rejects_overflowing_ranges_and_impossible_counts() {
        assert_eq!(record_size(1, 1, core::iter::once(5)), Some((1, 1, 189)));
        assert!(record_size(usize::MAX, 0, core::iter::empty()).is_none());
        assert!(record_size(0, usize::MAX, core::iter::empty()).is_none());
        assert!(record_size(0, 1, core::iter::once(usize::MAX)).is_none());
        let mut cursor = Bytes { bytes: &[0], at: 1 };
        assert!(matches!(cursor.take(usize::MAX, "name"), Err(ReadListError::Short("name"))));
        assert_eq!(cursor.at, 1);

        let heap = blaze_own::testing::heap();
        let mut read = encode_handed(CrateItemKey(key(1, 0).0), &[], heap.alloc());
        read[44..48].copy_from_slice(&u32::MAX.to_le_bytes());
        assert!(matches!(
            check(&read, &|_| panic!("no handed crates"), heap.alloc()),
            Err(ReadListError::Short("the questions"))
        ));
        read[40..44].copy_from_slice(&u32::MAX.to_le_bytes());
        assert!(matches!(
            check(&read, &|_| panic!("invalid count reached dependency lookup"), heap.alloc()),
            Err(ReadListError::Short("the handed crates"))
        ));
    }

    #[test]
    fn replay_checks_the_effect_even_when_the_macro_source_is_unchanged() {
        use crate::crate_scope::{Form, hand};
        use crate::scope_record::{Parts, write};
        use blaze_zir::nested::MacroEffect;

        let frame = crate::tests::SyncFrame::new();
        let bump = frame.bump();
        let alloc = bump.alloc();
        let root = key(1, 0);
        let owner = CrateItemKey(root.0);
        let def = key(1, 1);
        let src = MacroSrc {
            name: "outer", module: root, export: true, local_inner: false, dollar_crate: None,
            body: MacroBody::Rules("() => { $crate::helper!() }"),
        };
        let asked = Asked::new_in(bump);
        asked.ask_macro(def, Some(src));
        asked.push(Question::macro_effect(def, Some(MacroEffect::NONE)));
        let read = encode(CrateItemKey(key(2, 0).0), &[(owner, ContentId([0; 32]))], &asked.take(), alloc);
        for effect in [MacroEffect::NONE, MacroEffect::ANY] {
            let effects = [(def, effect)];
            let parts = Parts {
                key: owner, root, edition: Edition::E2021, proc_key: None, errored: false, name: "dep",
                reaches: &[], modules: &[], enums: &[], macros: &[(def, src)], macro_effects: Some(&effects),
            };
            let bytes = crate::resolve::aligned(&write(&parts, alloc).expect("scope"), bump);
            for form in [Form::InPlace, Form::Heap] {
                let dep = hand(form, bytes, bump).expect("dependency");
                let stale = check(&read, &|_| Some(Some((0, ContentId([1; 32]), dep))), alloc).expect("replay");
                assert_eq!(stale.is_some(), effect != MacroEffect::NONE, "{form:?}");
            }
        }
    }

    #[test]
    fn summarize_dep_reads_groups_blooms_and_structural_questions() {
        let alloc = blaze_own::testing::heap().alloc();
        let m1 = key(1, 10);
        let m2 = key(1, 20);
        let mac = key(2, 30);
        let qs = [
            Question { kind: Kind::Name, module: m1, ns: Namespace::Types.byte(), name: "Foo", answer: ContentId([0; 32]) },
            Question { kind: Kind::Shadow, module: m1, ns: Namespace::Values.byte(), name: "bar", answer: ContentId([0; 32]) },
            Question { kind: Kind::Name, module: m2, ns: Namespace::Types.byte(), name: "Baz", answer: ContentId([0; 32]) },
            Question { kind: Kind::Globs, module: m2, ns: 0, name: "", answer: ContentId([0; 32]) },
            Question { kind: Kind::Macro, module: mac, ns: 0, name: "", answer: ContentId([0; 32]) },
        ];
        let summary = summarize_dep_reads(&qs, alloc);
        assert_eq!(summary.len(), 3);
        assert_eq!(summary[0].module, Some(m1));
        assert!(!summary[0].structural);
        assert_eq!(
            summary[0].bloom,
            crate::scope_record::name_bloom_bits(Namespace::Types, "Foo")
                | crate::scope_record::name_bloom_bits(Namespace::Values, "bar")
        );
        assert_eq!(summary[1].module, Some(m2));
        assert!(summary[1].structural);
        assert_eq!(summary[1].bloom, u128::MAX);
        assert_eq!(summary[2].crate_prefix, mac.crate_prefix());
        assert_eq!(summary[2].module, None);
        assert!(summary[2].structural);
        assert_eq!(summary[2].bloom, u128::MAX);

        let exports = summarize_export_reads(&qs, alloc);
        assert!(exports.contains(&DepExportRead::Symbol {
            crate_prefix: m1.crate_prefix(),
            module: m1,
            name: crate::cell_key::cell_key(Namespace::Types, "Foo"),
        }));
        assert!(exports.contains(&DepExportRead::Symbol {
            crate_prefix: m1.crate_prefix(),
            module: m1,
            name: crate::cell_key::cell_key(Namespace::Values, "bar"),
        }));
        assert!(exports.contains(&DepExportRead::Module {
            crate_prefix: m2.crate_prefix(),
            module: m2,
        }));
        assert!(exports.contains(&DepExportRead::Macro {
            crate_prefix: mac.crate_prefix(),
            def: mac,
        }));
        assert!(
            !exports.contains(&DepExportRead::Module { crate_prefix: m1.crate_prefix(), module: m1 }),
            "explicit per-symbol reads on m1 must not emit a coarse Module read"
        );
    }

    #[test]
    fn direct_name_question_stays_per_symbol_and_matches_name_digest() {
        let alloc = blaze_own::testing::heap().alloc();
        let m1 = key(3, 1);
        let target = key(3, 2);
        let binding = Binding {
            def: Def::module(target),
            vis: Visibility::Public,
            origin: blaze_surface::Origin::Declared,
            expansion: 0,
            state: BindingState::Determined,
        };
        let q = Question::direct_name(m1, Namespace::Types, "mem", binding);
        assert_eq!(q.kind, Kind::Name);
        assert_eq!(q.answer, name_digest(&NameAnswer::from(Some(binding))));

        let mod_reads = summarize_dep_reads(&[q], alloc);
        assert_eq!(mod_reads.len(), 1);
        assert_eq!(mod_reads[0].module, Some(m1));
        assert!(!mod_reads[0].structural, "direct binding hit must not be marked structural");
        assert_eq!(mod_reads[0].bloom, crate::scope_record::name_bloom_bits(Namespace::Types, "mem"));

        let exp_reads = summarize_export_reads(&[q], alloc);
        assert_eq!(
            exp_reads.as_slice(),
            &[DepExportRead::Symbol {
                crate_prefix: m1.crate_prefix(),
                module: m1,
                name: crate::cell_key::cell_key(Namespace::Types, "mem"),
            }]
        );
    }
}
