//! A checked body's read list, reduced where the check finishes.
//!
//! A read list exists to be written with the body's record, so a later run checks the record
//! against today's facts. Nothing of the same run reads a body's list after its check: the two
//! later steps that name it want a digest of it, and only that: the code record's key
//! ([`crate::code_records::body_digest`], the record walk of `run.rs`) and a test's code
//! identity (`program/suite.rs`). So the check's one caller that keeps bodies,
//! [`check_body_asked`], files the list out of the `Checked` ([`blaze_typeck::Checked::file_out`]),
//! reduces it at once to a [`ReadsDigest`] in the store ([`Digests`], by the body's owner) and
//! drops it: its memory goes back to the allocator it came from (the checker's, `Global`) before
//! the next body is checked. The `Checked` that lives on (the reach walk's bodies, the program's
//! table) holds an empty list. 16,317 bodies of a hello world held 254.5 MB of lists until the
//! program was made (port27/hello-1116/TABLES-NOTES.md, "Peak attribution", holder 4).
//!
//! [`check_body_filed`] hands the list itself back, for the one caller that files it whole:
//! `project.rs` (a body's verdict lists its reads as facts).
//!
//! A body checked twice in one run (a `main` the walk reaches too, a constant's body) files the
//! same digest: the check reads the same records whatever was checked before it (check.rs).
//! Two different digests under one owner are [`CheckFail::ReadsDiffer`], never a second write
//! (rule 21).

use core::hash::Hash;
use std::alloc::Global;

use blaze_hash::cap::Map;
use blaze_ids::{ContentId, Hasher};
use blaze_own::Alloc;
use crate::guarded::SharedVec;
use blaze_own::cap::Vec as CapVec;
use blaze_typeck as tc;
use blaze_typeck::{ItemKey, ReadList};

use super::body::Body;
use super::check::{BodyScope, CheckFail, Records};
use super::source::NamesSource;
use crate::guarded::{Covariant, ExtendScratch, OwnedVec, guard};
use super::reads::Read;

const READS_DOMAIN: &str = "blaze-ladder checked body read list 1";

/// Anonymous defaults have their own path tables and visibility. Their
/// questions have already been resolved to facts by the time we file them.
pub struct FiledList<'a> {
    pub body: ReadList<'a>,
    pub defaults: OwnedVec<'a, Read>,
}

impl FiledList<'_> {
    fn len(&self) -> usize {
        self.body.questions().len().saturating_add(self.defaults.len())
    }
}

impl<'a> core::ops::Deref for FiledList<'a> {
    type Target = ReadList<'a>;

    fn deref(&self) -> &Self::Target {
        &self.body
    }
}

/// The checker's filed rows plus the facts checked at declaration sites.
pub struct Filed {
    pub reads: FiledList<'static>,
    pub needs: tc::Needs<'static>,
    live_bytes: usize,
}

impl Filed {
    fn new(raw: tc::Filed<'static>, defaults: OwnedVec<'static, Read>) -> Self {
        let live_bytes = raw.live_bytes().saturating_add(defaults.capacity().saturating_mul(core::mem::size_of::<Read>()));
        Self { reads: FiledList { body: raw.reads, defaults }, needs: raw.needs, live_bytes }
    }

    pub fn live_bytes(&self) -> usize {
        self.live_bytes
    }
}

/// The digest of one body's read list: each question (sorted, as the checker keeps them, its
/// derived `Hash` written at fixed widths, `code_records::Fixed`) with its answer's hash, and
/// their count. What a later step of the run reads of a body's list.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct ReadsDigest(pub ContentId);

impl ReadsDigest {
    /// The digest of `list`; `scratch` holds one question's bytes at a time.
    pub fn of(list: &FiledList<'_>, scratch: Alloc<'_>) -> ReadsDigest {
        digest_rows(list, scratch, None)
    }
}

/// The digest of `list` ([`ReadsDigest::of`]); with `keep`, also each row's [`KeptRow`]
/// pushed there, in the list's (sorted) order.
fn digest_rows(list: &FiledList<'_>, scratch: Alloc<'_>, mut keep: Option<&mut Covariant<'_, CapVec<KeptRow>>>) -> ReadsDigest {
    let mut h = Hasher::new(READS_DOMAIN);
    let questions = list.body.questions();
    let answers = list.body.rows.column::<1>();
    h.update(&u64::try_from(questions.len()).unwrap_or(u64::MAX).to_le_bytes());
    let mut bytes = Covariant::new(CapVec::new(), scratch);
    for (q, answer) in questions.iter().zip(answers) {
        bytes.clear();
        q.hash(&mut crate::code_records::Fixed(&mut bytes));
        h.part(&bytes);
        h.update(&answer.to_le_bytes());
        if let Some(keep) = keep.as_deref_mut() {
            with alloc = keep.get().1 {
                keep.push(KeptRow { question: question_print(&bytes), answer: *answer });
            }
        }
    }
    if !list.defaults.is_empty() {
        h.part(b"parameter defaults");
        for row in list.defaults.iter() {
            let fact = row.fact.bytes();
            let answer = row.answer.unwrap_or(0);
            h.part(&fact);
            h.update(&[u8::from(row.answer.is_some())]);
            h.update(&answer.to_le_bytes());
            if let Some(keep) = keep.as_deref_mut() {
                keep.push_in(KeptRow { question: question_print(&fact), answer });
            }
        }
    }
    ReadsDigest(h.finish())
}

const ROW_DOMAIN: &str = "blaze-ladder kept read-list row 1";

/// A question's fingerprint, from its fixed-width bytes: in-process only, never written.
fn question_print(bytes: &[u8]) -> u64 {
    let id = Hasher::new(ROW_DOMAIN).update(bytes).finish();
    let mut first = [0u8; 8];
    for (dst, src) in first.iter_mut().zip(id.0.iter()) {
        *dst = *src;
    }
    u64::from_le_bytes(first)
}

/// The most rows of a list whose rows [`Digests`] keeps beside its digest, so a second check
/// that reads other answers names the first row that differs (rule 19). A constant's body
/// (the class this exists for: tempo's census, "checking .. again read other answers") reads
/// about 40 (tests/front2_const_reads_once.rs: 39 and 40); 16 bytes a row, so at most 1 KiB a
/// body, and nothing for a longer list.
pub const MOST_KEPT_ROWS: usize = 64;

/// One row of a kept list: its question's fingerprint and its answer's hash.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct KeptRow {
    question: u64,
    answer: u64,
}

/// What one owner's first check filed.
#[derive(Clone, Copy)]
struct FiledReads {
    digest: ReadsDigest,
    count: u32,
    /// Its rows in `Digests::rows` (start, end), if the list had at most [`MOST_KEPT_ROWS`].
    kept: Option<(usize, usize)>,
}

/// Where two checks of one body read differently ([`CheckFail::ReadsDiffer`]): the rows of
/// the second check that the first did not read as it did, by question, and how many of the
/// first check's questions the second did not ask. `first_kept` false: the first list was
/// longer than [`MOST_KEPT_ROWS`] and only its row count is known.
#[derive(Debug)]
pub struct ReadsDiff {
    pub first_rows: u32,
    pub second_rows: u32,
    pub first_kept: bool,
    /// Each second-check row not in the first, in question order: the question, its answer
    /// now, and the first check's answer to the same question (`None`: not asked then). At
    /// most [`MOST_DIFF_ROWS`].
    pub second_only: SharedVec<(tc::Question, u64, Option<u64>), Global>,
    pub changed_defaults: SharedVec<Read, Global>,
    /// How many rows of the second check differ in all (`second_only` holds the first ones).
    pub second_differ: u32,
    /// How many of the first check's questions the second did not ask.
    pub first_only: u32,
    /// The checked body, by path, and each `second_only` row's item, by path (rule 19): filled
    /// where the store is at hand ([`check_body_asked`]), else empty.
    pub shown: SharedVec<Box<str, Global>, Global>,
}

/// The most differing rows a [`ReadsDiff`] names.
pub const MOST_DIFF_ROWS: usize = 4;

/// The item a question is about, if it names one.
pub(super) fn question_item(q: &tc::Question) -> Option<ItemKey> {
    use tc::Question as Q;
    match *q {
        Q::FnSig(k) | Q::Predicates(k) | Q::Adt(k) | Q::ImplsOf(k, _) | Q::ImplHeader(k) | Q::AssocItem(k, _) | Q::Const(k) | Q::Opaque(k) | Q::Attrs(k) | Q::TraitDef(k) | Q::AssocParent(k) => Some(k),
        Q::ConstHolds(k, _) | Q::ConstParams(k) | Q::Closure(k, _) | Q::Coroutine(k, _)
        | Q::AssocGenerics(k, _) | Q::TypeAlias(k) | Q::FieldDefaults(k) | Q::MemberVisible(k, _)
        | Q::MemberUnstable(k, _) | Q::AdtHeader(k) | Q::ConstCall(k) | Q::SameCrate(k) => Some(k),
        Q::Inherent(tc::Shape::Adt(k), _) => Some(k),
        Q::Inherent(..) | Q::TraitsInScope(_) | Q::Path(..) | Q::Lang(_) | Q::LangPath(_) => None,
    }
}

impl ReadsDiff {
    /// Names the body `owner` and each differing row's item by path, as [`super::check::key_shown`] does.
    fn name<'n, S: NamesSource<'n>>(&mut self, r: &Records<'_, 'n, S>, owner: ItemKey) {
        self.shown.clear();
        self.shown.push_in(super::check::key_shown(r, owner));
        for (q, _, _) in self.second_only.iter() {
            self.shown.push_in(match question_item(q) {
                Some(k) => super::check::key_shown(r, k),
                None => Box::from("-"),
            });
        }
    }
}

impl core::fmt::Display for ReadsDiff {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        if let Some(body) = self.shown.first() {
            write!(f, "the body of {body}: ")?;
        }
        write!(f, "first check {} reads, second {}", self.first_rows, self.second_rows)?;
        if !self.first_kept {
            return write!(f, "; the first list was longer than {MOST_KEPT_ROWS} rows, not kept");
        }
        write!(f, "; {} second-check rows differ, {} first-check questions not asked again", self.second_differ, self.first_only)?;
        for (at, (q, now, then)) in self.second_only.iter().enumerate() {
            match then {
                Some(then) => write!(f, "; {q:?} answered {then:#018x} first, {now:#018x} second")?,
                None => write!(f, "; {q:?} asked only by the second check (answer {now:#018x})")?,
            }
            if let Some(item) = self.shown.as_slice().get(at + 1) {
                write!(f, " [{item}]")?;
            }
        }
        for row in self.changed_defaults.iter() {
            write!(f, "; parameter default read {row:?}")?;
        }
        Ok(())
    }
}

/// Each checked body's [`ReadsDigest`], by its owner: the run's one copy of what its bodies
/// read, kept in the store ([`super::heads::Store::reads`]). About 50 bytes a body, and 16 a
/// row for a list of at most [`MOST_KEPT_ROWS`] rows (the refusal's evidence).
pub struct Digests {
    by_owner: Covariant<'static, Map<ItemKey, FiledReads>>,
    rows: Covariant<'static, CapVec<KeptRow>>,
}

impl Digests {
    pub fn new_in(alloc: Alloc<'static>) -> Digests {
        Digests { by_owner: Covariant::new(Map::new(), alloc), rows: Covariant::new(CapVec::new(), alloc) }
    }

    pub fn clear(&mut self) {
        let Digests { by_owner, rows } = self;
        by_owner.clear();
        rows.clear();
    }

    /// `list`, read by a clean check of `owner`'s body, filed as its digest (and its rows, for
    /// a list of at most [`MOST_KEPT_ROWS`]); `scratch` holds one question's bytes at a time.
    /// A digest already filed for `owner` must be the same: another is
    /// [`CheckFail::ReadsDiffer`], naming the rows that differ, and the first stays.
    pub fn file(&mut self, owner: ItemKey, list: &FiledList<'_>, scratch: Alloc<'_>) -> Result<(), CheckFail> {
        let count = list.len();
        if let Some(had) = self.by_owner.get().0.get(&owner).copied() {
            if had.digest == ReadsDigest::of(list, scratch) {
                return Ok(());
            }
            return Err(CheckFail::ReadsDiffer { owner, diff: Box::new(self.diff(had, list, scratch)) });
        }
        let filed = if count <= MOST_KEPT_ROWS {
            let start = self.rows.len();
            let digest = digest_rows(list, scratch, Some(&mut self.rows));
            FiledReads { digest, count: u32::try_from(count).unwrap_or(u32::MAX), kept: Some((start, self.rows.len())) }
        } else {
            FiledReads { digest: ReadsDigest::of(list, scratch), count: u32::try_from(count).unwrap_or(u32::MAX), kept: None }
        };
        with alloc = self.by_owner.get().1 { self.by_owner.insert(owner, filed); }
        Ok(())
    }

    /// How `list` differs from the first check's rows `had`.
    fn diff(&self, had: FiledReads, list: &FiledList<'_>, scratch: Alloc<'_>) -> ReadsDiff {
        let questions = list.body.questions();
        let mut diff = ReadsDiff { first_rows: had.count, second_rows: u32::try_from(list.len()).unwrap_or(u32::MAX), first_kept: false, second_only: SharedVec::new_in(Global), changed_defaults: SharedVec::new_in(Global), second_differ: 0, first_only: 0, shown: SharedVec::new_in(Global) };
        let Some(first) = had.kept.and_then(|(start, end)| self.rows.as_slice().get(start..end)) else { return diff };
        diff.first_kept = true;
        let mut now = OwnedVec::with_capacity_in(list.len(), scratch);
        let _ = digest_rows(list, scratch, Some(&mut now));
        for (&question, row) in questions.iter().zip(now.iter()) {
            let then = first.iter().find(|r| r.question == row.question);
            if then.is_some_and(|t| t.answer == row.answer) {
                continue;
            }
            diff.second_differ = diff.second_differ.saturating_add(1);
            if diff.second_only.len() < MOST_DIFF_ROWS {
                diff.second_only.push_in((question, row.answer, then.map(|t| t.answer)));
            }
        }
        for (&site, row) in list.defaults.iter().zip(now.iter().skip(questions.len())) {
            if !first.contains(row) {
                diff.second_differ = diff.second_differ.saturating_add(1);
                if diff.changed_defaults.len() < MOST_DIFF_ROWS {
                    diff.changed_defaults.push_in(site);
                }
            }
        }
        diff.first_only = u32::try_from(first.iter().filter(|t| !now.iter().any(|r| r.question == t.question)).count()).unwrap_or(u32::MAX);
        diff
    }

    /// The digest filed for `owner`'s body, if it was checked clean in this run.
    pub fn get(&self, owner: ItemKey) -> Option<ReadsDigest> {
        self.by_owner.get().0.get(&owner).map(|f| f.digest)
    }

    /// How many bodies filed one.
    pub fn len(&self) -> usize {
        self.by_owner.len()
    }

    pub fn is_empty(&self) -> bool {
        self.by_owner.is_empty()
    }
}

/// `check_body_counted` that also leaves, in `asked`, what a check that did NOT end in a
/// clean `Checked` asked of the world (front2 reads.rs: every body has a read list): the read
/// list of a run that finished but is returned as a failure (diagnostics, or a gap answered as
/// missing), and the questions of the last round that ended in a need. A clean check's list is
/// reduced to its [`ReadsDigest`], filed in `r.store.reads` by the body's owner, and dropped:
/// the `Checked` returned holds an empty list (the module doc). What is left in `asked` is a
/// report, never an input to the outcome.
pub fn check_body_asked<'n, S: NamesSource<'n>>(
    r: &mut Records<'_, 'n, S>,
    body: &Body<'_>,
    scope: &BodyScope<'_>,
    count: Option<(&mut tc::Tally, &dyn tc::Clock)>,
    asked: Option<&mut super::reads::Asked<'_>>,
) -> Result<tc::Checked<'static>, CheckFail> {
    check_body_keyed(r, body, scope, count, asked, None).map(|(done, _)| done)
}

/// Checks whether a body checked while provisional impl headers were active (`provisional_used`)
/// actually projected a pending associated type of any of those provisional impls. If so, returns
/// the `waiting_const` of that provisional impl so the check is refused as a cycle instead of
/// observing a missing associated type or falling back to a trait default.
fn provisional_pending_assoc_cycle(
    store: &super::heads::Store<'_>,
    body: &Body<'_>,
    done: &tc::Checked<'_>,
    used: &[ItemKey],
) -> Option<blaze_id::ItemKey> using alloc: Alloc<'_> {
    const MOST_WALK: u32 = 1 << 16;
    let matches_pending = |trait_: ItemKey, name: tc::Name| -> Option<blaze_id::ItemKey> {
        for &ck in used {
            if let Some(p) = store.provisional_impls.get(&ck) {
                if p.head.trait_ == Some(trait_) && p.pending_assoc.iter().any(|&n| n == name) {
                    return Some(p.waiting_const);
                }
            }
        }
        None
    };
    for proj in done.selected.iter() {
        if let (Some(name), tc::Selected::Impl { imp, .. }) = (proj.name, proj.selected) {
            if used.iter().any(|&ck| ck == imp) {
                if let Some(p) = store.provisional_impls.get(&imp) {
                    if p.pending_assoc.iter().any(|&n| n == name) {
                        return Some(p.waiting_const);
                    }
                }
            }
        }
    }
    let Ok(tys) = body.tys.view(&store.tys) else { return None };
    let mut work = Covariant::new(CapVec::new(), alloc);
    work.extend_from_slice(&body.typeck.type_lists);
    for &opt in body.typeck.opt_types.iter() {
        if let Some(t) = opt {
            work.push(t);
        }
    }
    for &(_, t) in body.typeck.legacy_args.iter() {
        work.push(t);
    }
    for e in body.typeck.exprs.iter() {
        match *e {
            tc::Expr::Cast { ty, .. } | tc::Expr::OffsetOf { ty, .. } => work.push(ty),
            tc::Expr::Repeat { len, .. } => work.push(len),
            tc::Expr::Closure { ret: Some(ty), .. } => work.push(ty),
            tc::Expr::Closure { ret: None, .. }
            | tc::Expr::Missing | tc::Expr::Lit(..) | tc::Expr::Local(..) | tc::Expr::Path(..) | tc::Expr::Paren(..) | tc::Expr::Block { .. }
            | tc::Expr::If { .. } | tc::Expr::Let { .. } | tc::Expr::Match { .. } | tc::Expr::Loop { .. } | tc::Expr::Break { .. }
            | tc::Expr::Continue { .. } | tc::Expr::Return { .. } | tc::Expr::Become { .. } | tc::Expr::Call { .. } | tc::Expr::MethodCall { .. }
            | tc::Expr::Field { .. } | tc::Expr::TupleField { .. } | tc::Expr::Unary { .. } | tc::Expr::Binary { .. } | tc::Expr::Assign { .. }
            | tc::Expr::AssignOp { .. } | tc::Expr::Ref { .. } | tc::Expr::Tuple { .. } | tc::Expr::Array { .. } | tc::Expr::Struct { .. }
            | tc::Expr::Record { .. } | tc::Expr::Index { .. } | tc::Expr::FormatArgs { .. } | tc::Expr::Await(..) | tc::Expr::Do(..)
            | tc::Expr::Defer(..) | tc::Expr::AsyncBlock { .. } | tc::Expr::Underscore | tc::Expr::RawRef { .. } | tc::Expr::OutRef { .. }
            | tc::Expr::ConstBlock { .. } | tc::Expr::Asm { .. } => {}
        }
    }
    for s in body.typeck.stmts.iter() {
        if let tc::Stmt::Let { ty: Some(ty), .. } = *s {
            work.push(ty);
        }
    }
    for p in body.typeck.pats.iter() {
        if let tc::Pat::Bind { ty: Some(ty), .. } = *p {
            work.push(ty);
        }
    }
    for p in body.typeck.paths.iter() {
        if let Some(anchor) = p.anchor {
            work.push(anchor.ty);
        }
    }
    for site in body.typeck.inline_fors.iter() {
        if let blaze_typeck::zir::InlineForKind::Variants { ty, .. }
        | blaze_typeck::zir::InlineForKind::Fields { ty, .. } = site.kind
        {
            work.push(ty);
        }
    }
    let mut steps = 0u32;
    while let Some(ty) = work.pop() {
        steps += 1;
        if steps > MOST_WALK {
            break;
        }
        let Some(node) = tys.get(ty).copied() else { continue };
        match node {
            tc::PNode::Alias { trait_, name, args } => {
                if let Some(waiting) = matches_pending(trait_, name) {
                    return Some(waiting);
                }
                if let Ok(list) = tys.list(args) {
                    work.extend_from_slice(list);
                }
            }
            tc::PNode::Tuple(l)
            | tc::PNode::Record(_, l)
            | tc::PNode::Union(l)
            | tc::PNode::Adt(_, l)
            | tc::PNode::FnDef(_, l)
            | tc::PNode::FnPtr(l, _)
            | tc::PNode::Opaque(_, l)
            | tc::PNode::Dynamic(l)
            | tc::PNode::ExTrait(_, l)
            | tc::PNode::Closure { args: l, .. }
            | tc::PNode::Coroutine { args: l, .. } => {
                if let Ok(list) = tys.list(l) {
                    work.extend_from_slice(list);
                }
            }
            tc::PNode::Ref(_, p) | tc::PNode::OutRef(p) | tc::PNode::Ptr(_, p) | tc::PNode::Slice(p) | tc::PNode::ConstValue { ty: p, .. } => work.push(p),
            tc::PNode::Array(e, n) => {
                work.push(e);
                work.push(n);
            }
            tc::PNode::Pat(b, l) => {
                work.push(b);
                if let Ok(list) = tys.list(l) {
                    work.extend_from_slice(list);
                }
            }
            tc::PNode::Future(_, output, interior) => {
                work.push(output);
                work.push(interior);
            }
            tc::PNode::ExProj { trait_, name, args, term } => {
                if let Some(waiting) = matches_pending(trait_, name) {
                    return Some(waiting);
                }
                if let Ok(list) = tys.list(args) {
                    work.extend_from_slice(list);
                }
                work.push(term);
            }
            tc::PNode::Bool
            | tc::PNode::Char
            | tc::PNode::Int(_)
            | tc::PNode::Uint(_)
            | tc::PNode::Float(_)
            | tc::PNode::Str
            | tc::PNode::Never
            | tc::PNode::Param(_)
            | tc::PNode::ConstParam(_)
            | tc::PNode::Foreign(_)
            | tc::PNode::ExAuto(_)
            | tc::PNode::Infer
            | tc::PNode::Error => {}
        }
    }
    None
}

/// [`check_body_asked`] that also leaves the last round's ground root goal digests in
/// `root_keys` (check.rs `check_body_metered`).
pub(crate) fn check_body_keyed<'n, S: NamesSource<'n>>(
    r: &mut Records<'_, 'n, S>,
    body: &Body<'_>,
    scope: &BodyScope<'_>,
    count: Option<(&mut tc::Tally, &dyn tc::Clock)>,
    asked: Option<&mut super::reads::Asked<'_>>,
    root_keys: Option<&mut std::vec::Vec<u64, Global>>,
) -> Result<(tc::Checked<'static>, super::check::CallReport), CheckFail> {
    r.store.provisional_used.borrow_mut().clear();
    // Defer auto-trait goals on async futures whose superset interior fails, then decide them on
    // each async block's exact witness interior (stalled_goals.rs, borrows.rs `witness_and_decide`),
    // matching `ProjectWorld::check` and `ProjectWorld::check_borrows`. `check_counted` has no
    // deferring entry and keeps `Stalls::Gap`.
    let stalls = if count.is_none() { super::stalled_goals::Stalls::Decide } else { super::stalled_goals::Stalls::Gap };
    let (mut done, report, _, defaults) = super::check::check_rounds_as(r, body, scope, count, asked, stalls, root_keys)?;
    let scratch = r.store.work_alloc();
    let owner = body.typeck.owner;
    let mut used_provisional = false;
    if !r.store.provisional_used.borrow().is_empty() {
        used_provisional = true;
        let used = r.store.provisional_used.borrow();
        let cycle = with alloc = scratch {
            provisional_pending_assoc_cycle(r.store, body, &done, &used)
        };
        drop(used);
        r.store.provisional_used.borrow_mut().clear();
        if let Some(waiting) = cycle {
            return Err(super::check::const_nested_fail(r, owner, waiting));
        }
    }
    // Runtime closures and opaque types use the same projected ordinals.
    super::opaque_auto::file(r, body, &done)?;
    if !done.stalled.is_empty() {
        let mut decision_reads = guard(CapVec::new(), scratch);
        let at = body.typeck.expr_ranges.get(body.typeck.root.ix()).copied().unwrap_or(tc::Range { start: 0, end: 0 });
        match super::borrows::witness_and_decide(r, body, &done, &mut ExtendScratch(&mut decision_reads.0, scratch), scratch) {
            super::stalled_goals::Decision::Nothing | super::stalled_goals::Decision::Proved => {
                done.stalled.clear();
            }
            super::stalled_goals::Decision::Findings(found) => {
                let diags = found
                    .into_items()
                    .map(|d| (tc::DiagCode::Unsatisfied, tc::Range { start: d.start, end: d.end }, d.text.as_str().into()))
                    .collect();
                return Err(super::check::said(r, owner, diags, scratch));
            }
            super::stalled_goals::Decision::Gaps(gaps) => {
                return Err(CheckFail::Gap { owner, gaps });
            }
            super::stalled_goals::Decision::Refused(super::project::Refused::Check(fail)) => {
                return Err(fail);
            }
            super::stalled_goals::Decision::Refused(_) => {
                return Err(CheckFail::Check {
                    owner,
                    error: tc::CheckError::FutureWitness {
                        reason: "deciding the stalled auto-trait goals of an async body refused",
                        at,
                    },
                });
            }
            super::stalled_goals::Decision::Reads(_) => {
                return Err(CheckFail::Check {
                    owner,
                    error: tc::CheckError::FutureWitness {
                        reason: "deciding the stalled auto-trait goals of an async body failed to record its read list",
                        at,
                    },
                });
            }
        }
    }
    let filed = Filed::new(done.file_out(), defaults);
    // A check that read a provisional impl header during constant evaluation does not file its
    // read-list digest: once the impl's associated types finish, subsequent checks read the
    // complete `ImplHead` and file its one canonical digest.
    if !used_provisional {
        match r.store.reads.file(owner, &filed.reads, scratch) {
            Ok(()) => {}
            Err(CheckFail::ReadsDiffer { owner, mut diff }) => {
                diff.name(r, owner);
                return Err(CheckFail::ReadsDiffer { owner, diff });
            }
            Err(other) => return Err(other),
        }
    }
    drop(filed);
    Ok((done, report))
}

/// [`check_body_asked`] for the one caller that files a clean check's list whole (`project.rs`:
/// the body's facts): the `Checked`, its list and needs moved out beside it. Its read list is
/// not filed in the store (the caller holds it); its closures are, as `check_body_asked` files
/// them (front2 foreign_closures.rs).
pub fn check_body_filed<'n, S: NamesSource<'n>>(
    r: &mut Records<'_, 'n, S>,
    body: &Body<'_>,
    scope: &BodyScope<'_>,
    count: Option<(&mut tc::Tally, &dyn tc::Clock)>,
    asked: Option<&mut super::reads::Asked<'_>>,
) -> Result<(tc::Checked<'static>, Filed), CheckFail> {
    check_body_filed_as(r, body, scope, count, asked, super::stalled_goals::Stalls::Gap)
}

/// [`check_body_filed`] with the check's entry for a stalled auto-trait goal named (front2
/// stalled_goals.rs `Stalls`): `ProjectWorld::check_borrows` alone passes `Stalls::Decide`.
pub fn check_body_filed_as<'n, S: NamesSource<'n>>(
    r: &mut Records<'_, 'n, S>,
    body: &Body<'_>,
    scope: &BodyScope<'_>,
    count: Option<(&mut tc::Tally, &dyn tc::Clock)>,
    asked: Option<&mut super::reads::Asked<'_>>,
    stalls: super::stalled_goals::Stalls,
) -> Result<(tc::Checked<'static>, Filed), CheckFail> {
    check_body_filed_with_findings(r, body, scope, count, asked, stalls)
        .map(|(done, filed, _, _)| (done, filed))
}

pub(super) fn check_body_filed_with_findings<'n, S: NamesSource<'n>>(
    r: &mut Records<'_, 'n, S>,
    body: &Body<'_>,
    scope: &BodyScope<'_>,
    count: Option<(&mut tc::Tally, &dyn tc::Clock)>,
    asked: Option<&mut super::reads::Asked<'_>>,
    stalls: super::stalled_goals::Stalls,
) -> Result<(tc::Checked<'static>, Filed, super::check::SemanticFindings<'static>, super::check::CallReport), CheckFail> {
    let (mut done, report, findings, defaults) = super::check::check_rounds_as(r, body, scope, count, asked, stalls, None)?;
    // Runtime closures and opaque types use the same projected ordinals.
    super::opaque_auto::file(r, body, &done)?;
    let filed = Filed::new(done.file_out(), defaults);
    Ok((done, filed, findings, report))
}

#[cfg(test)]
mod tests {
    use blaze_own::Soa;
    use blaze_typeck::{ItemKey, LangItem, Question, ReadList};

    use super::{CheckFail, Digests, FiledList, OwnedVec};

    fn list<'a>(rows: &[(Question, u64)], alloc: blaze_own::Alloc<'a>) -> FiledList<'a> {
        let mut out = Soa::new_in(alloc);
        for &row in rows {
            out.push(row);
        }
        FiledList { body: ReadList { rows: out }, defaults: OwnedVec::new_in(alloc) }
    }

    #[test]
    fn a_default_answer_alone_changes_the_filed_digest() {
        use crate::front2::reads::{Fact, FactKind, Read};

        let alloc = blaze_own::testing::heap().alloc();
        let mut digests = Digests::new_in(alloc);
        let mut rows = list(&[], alloc);
        let owner = ItemKey(7);
        let fact = Fact { kind: FactKind::Name, key: 8, detail: 9 };
        rows.defaults.push_in(Read { fact, answer: Some(1) });
        crate::must_ok(digests.file(owner, &rows, alloc), "initial default");
        rows.defaults.clear();
        let changed = Read { fact, answer: Some(2) };
        rows.defaults.push_in(changed);
        let Err(CheckFail::ReadsDiffer { diff, .. }) = digests.file(owner, &rows, alloc) else {
            panic!("changed default answer was not detected")
        };
        assert_eq!(diff.second_differ, 1);
        assert!(diff.changed_defaults.contains(&changed));
    }

    /// One owner filed twice: the same list is one digest; a list that answers one question
    /// otherwise and asks one more is refused, naming both rows and the first's answer.
    #[test]
    fn reads_differ_names_the_rows() {
        let alloc = blaze_own::testing::heap().alloc();
        let owner = ItemKey(7);
        let (sig, sized, copy) = (Question::FnSig(ItemKey(9)), Question::Lang(LangItem::Sized), Question::Lang(LangItem::Copy));
        let mut digests = Digests::new_in(blaze_own::testing::heap().alloc());
        crate::must_ok(digests.file(owner, &list(&[(sig, 1), (sized, 2)], alloc), alloc), "first filing");
        crate::must_ok(digests.file(owner, &list(&[(sig, 1), (sized, 2)], alloc), alloc), "the same list again is the same digest");
        let mut rows = [(sig, 1), (sized, 3), (copy, 4)];
        rows.sort_unstable();
        let Err(CheckFail::ReadsDiffer { diff, .. }) = digests.file(owner, &list(&rows, alloc), alloc) else { panic!("another list under one owner was filed") };
        assert_eq!((diff.first_rows, diff.second_rows, diff.second_differ, diff.first_only), (2, 3, 2, 0));
        assert!(diff.second_only.contains(&(sized, 3, Some(2))), "{diff}");
        assert!(diff.second_only.contains(&(copy, 4, None)), "{diff}");
        let shown = format!("{diff}");
        assert!(shown.contains("answered 0x0000000000000002 first, 0x0000000000000003 second"), "{shown}");
    }
}
