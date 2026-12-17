//! The type check of a project's OWN bodies through front2, for `blaze check`'s TYPES stage
//! (the "Driver and CLI" lane's caller): one [`ProjectWorld`] per command over the resolved
//! names, then one [`ProjectWorld::check`] per body, each giving a [`BodyVerdict`]: the
//! program's diagnostics with item-relative ranges, the world's gaps by their typed reasons,
//! the one refusal that stopped the body (never counted as a pass), and the digest of the read
//! list the check left. Nothing is printed and nothing is cached here: the caller keys and
//! keeps verdicts.
//!
//! "Own" is the program's crate, index 0 of `names` ([`super::Front2::new`]'s convention).

use blaze_effects::{CapSet, EffectCapBridge, EffectSet};
use blaze_id::ItemKey as LibKey;
use blaze_ids::ContentId;
use blaze_scope::body_macros::Prepares;
use blaze_hash::cap::{Map, OrderMap, Set};
use blaze_own::{Alloc, cap::{Box as CapBox, String, Vec}};
use crate::guarded::{Covariant, ExtendScratch, format_covariant, guard};
use blaze_scope::resolve::Names;

use super::Front2;
use super::FrontError;
use super::tables::cost::{Cost, Part};
use super::body::{Body, BodyError};
use super::lower_made::{LowerTarget, lower_made};
use super::buckets::Buckets;
use super::check::{CheckFail, Records, BuildOrder, eval_len, with_round_scratch};
use super::consts::{ConstFail, Consts};
use super::heads::{HeadError, Store, Want};
use super::keys::{MemberKind, checker_of};
use super::project_records::{BodySource, ByChain, ChainError, ChainOf, Listed, index_by_chain, list_bodies};
use super::reads::{Asked, BodyReads, Reach, ReadsError, facts_with_buckets};
use super::source::{self, NamesSource};
use super::spell::Spelling;
use super::types::Why;
use super::world_items::Gap;
use crate::refusal::SourceFile;
use blaze_typeck::{ExprId, PatId};
use blaze_typeck::{ItemKey as Ck, PNode, PTy};
pub use super::effects_driver::EffectInst;
use super::effects_driver::{Callback, EffectAir, EffectCallee, EffectCheckOutcome, EffectNeed, FnEffectSummary, check_body_effects_with_solver};

/// A head as the drive's `Signature` record (D114): the unit, its digest, its place.
pub mod head_digest;

/// Every body of the program, each checked once: the listed bodies and, through each body's
/// lowering, the fns declared in it ([`ProjectWorld::each_body`]).
pub mod every_body;

/// How many constants an array length in one body's heads may name before the body is
/// refused ([`Refused::Lengths`]): reach.rs's and the census's `MOST_LENS`.
pub(super) const MOST_LENS: u32 = 1024;

/// One body of the program's own crate: a free fn, `const` or `static` (its initializer), or a
/// fn or `const` member of an impl or a trait (`kind`: [`MemberKind::Fn`] or
/// [`MemberKind::Const`]; a member's key is made from its kind and its name, keys.rs
/// `filed_member`). The Reference, "Constant items" and "Static items": the initializer is an
/// expression of the declared type, checked as a body is ([`ProjectWorld::check`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum BodyRef<'n> {
    Free(LibKey),
    Member { container: LibKey, is_trait: bool, kind: MemberKind, name: &'n str },
}

/// Where a body is written: its item's file (an index into the crate's files) and its start
/// in that file, or `None` when a macro wrote it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BodyAt {
    pub file: u32,
    pub start: u32,
}

/// One diagnostic of a body: its code, what it is about, its range relative to the start of
/// the text the body was lowered from (a free fn's item text, a member's own text).
#[derive(Debug)]
pub struct BodyDiagnostic<'a> {
    pub code: &'static str,
    pub text: Covariant<'a, String>,
    pub start: u32,
    pub end: u32,
    /// The other places the text names, as data (item-relative ranges, like `start..end`):
    /// for a future that is not `Send`, where the value it holds is declared and the await it
    /// is held across. The printer turns each into `file:line:col`.
    pub notes: Covariant<'a, Vec<DiagNote>>,
}

/// A place a finding's text names besides its own range.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DiagNote {
    pub what: NoteKind,
    pub start: u32,
    pub end: u32,
}

/// What a [`DiagNote`]'s place is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NoteKind {
    /// Where a value an async block holds across an await is declared (a binding, a capture,
    /// a temporary's expression).
    HeldValue,
    /// The await a value is held across.
    HeldAcross,
}

/// A finding of a typed lint in a body (blaze-typeck `TypedFinding`, `args-inline` the first):
/// no error of the program's types; its level is the configuration's, at print time (rule 81).
#[derive(Debug)]
pub struct BodyLintFinding<'a> {
    /// The lint's name (blaze-lint `Rule::name`'s spelling: `args-inline`).
    pub lint: &'static str,
    /// The whole message, naming the item it is about (rule 19).
    pub text: Covariant<'a, String>,
    /// Item-relative (rule 71).
    pub start: u32,
    pub end: u32,
}

/// A construct of a checked body that the check could not decide (blaze-typeck `Undecided`):
/// no error and no pass, so the command files it as "not checked" (rule 3), never as clean.
#[derive(Debug)]
pub struct BodyUndecided<'a> {
    /// Why it is not checked (blaze-typeck `Undecided::says`).
    pub cause: &'static str,
    /// What it is about, naming the item (rule 19).
    pub text: Covariant<'a, String>,
    /// Item-relative (rule 71).
    pub start: u32,
    pub end: u32,
}

/// Why a body was not checked to its end: each a refusal, never a pass.
#[derive(Debug)]
pub enum Refused {
    /// A declaration with no body (`fn f();`, an intrinsic).
    NoBody,
    /// Lowering refused it.
    Lower(BodyError),
    /// Its names could not be spelled.
    Spell(Why),
    /// The head of its container (an impl, a trait) was refused.
    Container(HeadError),
    /// A member's container head files no fn of that name.
    MemberNotFiled,
    /// The member's own head was refused: its checker key; the store's `fn_gaps` row says why.
    MemberHead(blaze_typeck::ItemKey),
    /// An array length in its heads names a constant the evaluator refused.
    Length(ConstFail),
    /// More than [`MOST_LENS`] constants named by lengths.
    Lengths,
    /// The check itself stopped (a malformed body, a bound of the checker, a resolution, a
    /// record the world could not make): `CheckFail` minus its gaps and diagnostics.
    Check(CheckFail),
}

impl Refused {
    /// The refusal's class, for a table or a status line.
    pub fn text(&self) -> &'static str {
        match self {
            Refused::NoBody => "no body",
            Refused::Lower(_) => "lowering refused",
            Refused::Spell(_) => "spelling refused",
            Refused::Container(_) => "container head refused",
            Refused::MemberNotFiled => "member not filed",
            Refused::MemberHead(_) => "member head refused",
            Refused::Length(ConstFail::RequiredBody { .. }) => "a constant required by this body was refused",
            Refused::Length(_) => "array length constant refused",
            Refused::Lengths => "too many array length constants",
            Refused::Check(_) => "check stopped",
        }
    }
}

/// Bytes returned directly by blaze_typeck::checked_record::encode and encode_decided.
pub type CheckedBytes<'a> = blaze_own::Vec<u8, Alloc<'a>>;

/// The solver's ordered evidence for one effect diagnostic. Each step carries
/// the body whose item-relative span locates that step.
#[derive(Debug)]
pub struct EffectWitness<'a> {
    pub word: EffectSet,
    pub steps: Covariant<'a, Vec<blaze_effects::Step<EffectInst>>>,
}

/// What one body's check gave.
#[derive(Debug)]
pub struct BodyVerdict<'a> {
    /// The program's errors, sorted by range.
    pub diagnostics: Covariant<'a, Vec<BodyDiagnostic<'a>>>,
    pub effect_witnesses: Covariant<'a, Vec<EffectWitness<'a>>>,
    /// The typed lints' findings of a check that finished, sorted by range; none of them makes
    /// the body unclean ([`BodyVerdict::is_clean`]).
    pub findings: Covariant<'a, Vec<BodyLintFinding<'a>>>,
    /// What a check that finished could not decide, sorted by range: each is "not checked" to
    /// whoever prints the verdict ([`BodyUndecided`]).
    pub undecided: Covariant<'a, Vec<BodyUndecided<'a>>>,
    /// The questions the world could not answer yet, each typed (the body is then not checked).
    pub gaps: Covariant<'a, Vec<Gap>>,
    /// The one refusal that stopped the body, if any.
    pub refused: Option<Refused>,
    /// The digest of [`BodyVerdict::facts`] (`BodyReads::digest`): `Some` for a check that
    /// finished (clean or with diagnostics: the list is then whole, every fact with its
    /// answer), `None` for one that stopped or never ran, and for a list that was refused.
    pub reads: Option<ContentId>,
    /// The body's read list as facts (front2 reads.rs): what its check asked of the world, each
    /// with the digest of the answer it got, sorted by fact. Every body has one, whatever its
    /// verdict; `reach` says how far the check got. `Err`: a read that names no fact, by name.
    pub facts: Result<BodyReads<'a>, ReadsError>,
    /// The body's checked record (blaze-typeck checked_record.rs, D163 R1): the columns a run
    /// reads in place of checking it again, encoded once where the check left them (borrows.rs
    /// `check_borrows_in`). `None` for a verification owner or a check that did not finish or whose columns are not
    /// clean (a diagnostic, a stalled goal, an undecided place: the record keeps none); `Err`
    /// for a clean check the record refused, by name. Whether it is kept is the caller's (after
    /// a clean verdict, borrows included).
    /// Keep the external encoder's exact output buffer through task handoff to avoid a
    /// second allocation and copy of every checked record.
    pub typed: Option<Result<CheckedBytes<'a>, blaze_typeck::checked_record::CheckedRecordError>>,
}

impl BodyVerdict<'_> {
    /// Clean: no diagnostic, no gap, no refusal.
    pub fn is_clean(&self) -> bool {
        self.diagnostics.is_empty() && self.gaps.is_empty() && self.refused.is_none()
    }
}

/// The front end and its records over one command's names: made once, then one body at a time.
///
/// Its names come from the source `S` (`source::NamesSource`), in the shape of
/// `check::Records`: the names this command solved (`ProjectWorld<'n>`, made by
/// [`ProjectWorld::new`]) or each crate's records (`ProjectWorld<'n, &source::Records>`, made
/// by [`ProjectWorld::from_records`]). Every method is one function over both.
pub struct ProjectWorld<'n, S = &'n Names<'n>> {
    pub front: Front2<'n, S>,
    pub(super) store: Store<'n>,
    buckets: Option<Buckets>,
    consts: Consts<'n>,
    prepared: &'n Prepares<'n>,
    /// The command's allocator: the body index ([`ProjectWorld::chains`]) is made in it once.
    alloc: Alloc<'n>,
    /// The bodies by (file, chain), made by the first [`ProjectWorld::chains`].
    by_chain: Option<ByChain<'n>>,
}

impl<'n> ProjectWorld<'n> {
    /// The world over `names` (the program's crate at index 0, its files `user`), its frame
    /// the caller's, alive for the command; `alloc` is `'static` because the head store's
    /// tables are (`Store::new`).
    pub fn new(names: &'n Names<'n>, frame: &'n blaze_mem::Frame, user: &[SourceFile<'_>], alloc: Alloc<'static>) -> Result<ProjectWorld<'n>, FrontError> {
        let front = Front2::new(names, frame, user, alloc)?;
        let mut store = Store::new(front.index.lang("sized"), frame, alloc);
        store.pointers = super::receiver::Pointers::find(&front.index, front.resolver);
        let bump = frame.alloc(blaze_own::Erased::new(frame)).bump();
        let prepared = Prepares::new_in(bump);
        store.prepared = Some(prepared);
        Ok(ProjectWorld { front, store, buckets: None, consts: Consts::new_in(alloc), prepared, alloc, by_chain: None })
    }
}

impl<'n> ProjectWorld<'n, &'n source::Records<'n>> {
    /// The world over each crate's records, nothing solved in this command (the program's
    /// crate at index 0): `Front2::from_records`, which reads only the lang rows of
    /// `lang_crates`. What a record could not answer is in `records.errors()`: read it after
    /// each body, a verdict over a log that is not empty is void.
    pub fn from_records(records: &'n source::Records<'n>, frame: &'n blaze_mem::Frame, lang_crates: &[usize], alloc: Alloc<'static>) -> Result<ProjectWorld<'n, &'n source::Records<'n>>, FrontError> {
        let front = Front2::from_records(records, frame, lang_crates, alloc)?;
        let mut store = Store::new(front.index.lang("sized"), frame, alloc);
        store.pointers = super::receiver::Pointers::find(&front.index, front.resolver);
        let bump = frame.alloc(blaze_own::Erased::new(frame)).bump();
        let prepared = Prepares::new_in(bump);
        store.prepared = Some(prepared);
        Ok(ProjectWorld { front, store, buckets: None, consts: Consts::new_in(alloc), prepared, alloc, by_chain: None })
    }
}

impl<'n, S: BodySource<'n>> ProjectWorld<'n, S> {
    /// The run's sources a body's macro calls expand with (the crate's environment, texts and
    /// proc-macro runner: [`super::body_host::BodySources`]), set once by the command before
    /// any body (over records, or per body task over the view: tables/task.rs `BodyFrame`);
    /// until then every body `env!`, include and proc macro is refused by name.
    pub fn set_body_sources(&mut self, sources: &'n dyn super::body_host::BodySources) {
        self.store.sources = Some(sources);
    }

    /// Attaches a record-backed [`super::locals::BodyScopes`] supplier (D189 `RecordBodyScopes`)
    /// so held bodies resolve block scopes once from persisted `BZHB` + `BZMT` records instead of
    /// re-parsing per body.
    pub fn set_body_scopes(&mut self, scopes: &'n (dyn super::locals::BodyScopes + 'n)) {
        self.store.locals.read_body_scopes(scopes);
    }

    /// The world over a front end its caller made: front2 tables/task.rs makes one per BODY
    /// over the read-only view (`Tables`), so its key map, head store, impl index, constants
    /// and prepared macros are the task's own and nothing is kept from one body to the next.
    pub fn over(front: Front2<'n, S>, alloc: Alloc<'static>) -> ProjectWorld<'n, S> {
        Self::over_with(front, None, alloc)
    }

    /// As [`ProjectWorld::over`], sharing a caller-owned `prepared` macro table across a stretch
    /// of bodies so each body leaves 0 bytes in `front.frame` for `Prepares` and macro definitions
    /// are compiled once per stretch instead of leaked per body. When `prepared` is `None`,
    /// allocates a fresh `Prepares` in `front.frame`.
    pub fn over_with(front: Front2<'n, S>, prepared: Option<&'n Prepares<'n>>, alloc: Alloc<'static>) -> ProjectWorld<'n, S> {
        Self::over_with_pointers(front, prepared, None, alloc)
    }

    /// As [`ProjectWorld::over_with`], reusing pre-resolved [`super::receiver::Pointers`] across
    /// bodies in a stretch so `Box`/`Rc`/`Arc`/`Pin` are not resolved from scratch per body.
    pub fn over_with_pointers(
        front: Front2<'n, S>,
        prepared: Option<&'n Prepares<'n>>,
        pointers: Option<super::receiver::Pointers>,
        alloc: Alloc<'static>,
    ) -> ProjectWorld<'n, S> {
        let mut store = Store::new(front.index.lang("sized"), front.frame, alloc);
        store.pointers = pointers.unwrap_or_else(|| super::receiver::Pointers::find(&front.index, front.resolver));
        let prepared = match prepared.or(store.prepared) {
            Some(prepared) => prepared,
            None => {
                let bump = front.frame.alloc(blaze_own::Erased::new(front.frame)).bump();
                Prepares::new_in(bump)
            }
        };
        store.prepared = Some(prepared);
        ProjectWorld { front, store, buckets: None, consts: Consts::new_in(alloc), prepared, alloc, by_chain: None }
    }

    /// As [`ProjectWorld::over_with_pointers`], reusing an already-populated stretch [`Store`]
    /// (whose persistent head tables live in `HEADS_STRETCH_FRAME` and whose per-body scratch
    /// fields have been rebound to `work` via `Store::begin_body_reuse`), and optionally a
    /// stretch-reused [`Buckets`] wrapping a `HEADS_STRETCH_FRAME`-backed [`super::buckets::BucketIndex`].
    pub(super) fn over_with_store(
        front: Front2<'n, S>,
        mut store: Store<'n>,
        buckets: Option<Buckets>,
        prepared: Option<&'n Prepares<'n>>,
        alloc: Alloc<'static>,
    ) -> ProjectWorld<'n, S> {
        let prepared = match prepared.or(store.prepared) {
            Some(prepared) => prepared,
            None => {
                let bump = front.frame.alloc(blaze_own::Erased::new(front.frame)).bump();
                Prepares::new_in(bump)
            }
        };
        store.prepared = Some(prepared);
        ProjectWorld { front, store, buckets, consts: Consts::new_in(alloc), prepared, alloc, by_chain: None }
    }

    /// Consumes this per-body world, dropping its per-body `Buckets` answer tables and `Consts`,
    /// and returning its reusable [`Store`], [`super::keys::Keys`], and underlying
    /// [`super::buckets::BucketIndex`] (when buckets were initialized).
    pub(super) fn into_store_and_keys(self) -> (Store<'n>, super::keys::Keys, Option<super::buckets::BucketIndex>) {
        let bucket_index = self.buckets.map(Buckets::into_index);
        (self.store, self.front.keys, bucket_index)
    }

    /// The meter the checks file their parts in (front2 tables/cost.rs): a measurement only.
    pub fn set_cost(&mut self, cost: Option<&'n super::tables::cost::Cost<'n>>) {
        self.store.cost = cost;
    }

    /// The request's table of shared trait goals (front2 tables/goals.rs): every body checked
    /// over this world looks its root goals up there and puts what it solved.
    pub fn set_goal_share(&mut self, goals: Option<&'n dyn blaze_solve::share::GoalShare>) {
        self.store.goals = goals;
    }

    /// The shared goals the last body's check took, in order (blaze-solve `GoalHit`).
    pub fn goal_hits(&self) -> &[blaze_solve::share::GoalHit] {
        &self.store.goal_hits
    }

    /// How the head store meets a trait's members' needs (heads.rs `NeedsMet`).
    pub fn set_needs(&mut self, needs: super::heads::NeedsMet) {
        self.store.needs = needs;
    }

    /// How the store's world meets a head it lacks (front2 asks.rs, D161 step 3's seam): under
    /// `Once` the store's board is made now, from the store's per-body work allocator.
    pub fn set_asks(&mut self, met: super::asks::AsksMet) -> Result<(), blaze_core::claim_table::ClaimError> {
        self.store.asks = super::asks::Asks::of(met, self.store.work_alloc())?;
        Ok(())
    }

    /// The frozen heads the store files every head from (front2 tables/seeds.rs): it lowers none.
    pub fn set_seeds(&mut self, seeds: Option<&'n dyn super::tables::seeds::HeadSeed<'n>>) {
        self.store.seeds = seeds;
    }

    /// Capture the definitions the task evaluates, including its local bodies and callees.
    pub fn record_const_texts(&mut self) {
        use super::tables::recorder::{Recorder, RecorderOpts};
        self.store.maps.const_text_reads = Some(Recorder::new(RecorderOpts { alloc: self.store.work_alloc() }));
    }

    /// A pooled file job shares this world. Each subsequent body must receive
    /// the defining-text reads even for values the job has already computed.
    pub fn record_shared_const_texts(&mut self) {
        let alloc = self.store.work_alloc();
        self.store.maps.const_proofs.get_or_insert_with(|| super::heads::ConstProofs::new(alloc));
        self.record_const_texts();
    }

    /// The text reads for this body task. The engine places these on the defining files.
    pub fn take_const_texts(&mut self) -> Result<Covariant<'static, Vec<super::tables::recorder::TableRead>>, super::tables::recorder::ReadsFull> {
        // Without a recorder no reads can be certified. Report zero capacity to refuse the task.
        let reads = self.store.maps.const_text_reads.take()
            .ok_or(super::tables::recorder::ReadsFull { most: 0 })?;
        reads.distinct().map(|(keys, _)| keys)
    }

    /// Each head the store holds (a fn's, an ADT's, an impl's, a trait's, a constructor's), by
    /// checker key, in the store's order (callers sort): what a body's own store made for it.
    pub fn each_held_head(&self, f: &mut dyn FnMut(u128)) {
        let s = &self.store;
        s.fns.keys().chain(s.adts.keys()).chain(s.impls.keys()).chain(s.trait_defs.loaded_keys()).chain(s.ctors.keys()).for_each(|k| f(k.0));
    }

    /// Each library item directly referenced by the own-crate items in `own` (their supertraits,
    /// type aliases, ADT fields, impl headers, and fn/member signatures), plus any sysroot type
    /// or trait alias expanded while building those heads. Unlike [`Self::each_held_head`], this
    /// excludes compiler-synthesized lang-item supertraits (e.g. `MetaSized`/`PointeeSized`
    /// implied by `Sized`) unless an item in `own` names them directly.
    pub fn each_own_referenced_lib_item(
        &self,
        own: &[LibKey],
        alloc: Alloc<'_>,
        f: &mut dyn FnMut(LibKey),
    ) {
        let s = &self.store;
        let view = s.tys.view();
        let mut work = Covariant::new(Vec::new(), alloc);
        let emit_ck = |ck: Ck, out: &mut dyn FnMut(LibKey)| {
            if let Some(super::keys::Origin::Item(lib)) = self.front.keys.origin(ck) {
                out(*lib);
            }
        };
        let push_list = |list: blaze_typeck::List, work: &mut Vec<PTy>| {
            if let Ok(items) = view.list(list) {
                for &t in items {
                    with alloc = alloc { work.push(t); }
                }
            }
        };
        let push_fn = |ck: Ck, work: &mut Vec<PTy>| {
            if let Some(sig) = s.fns.get(&ck) {
                for &t in sig.inputs.iter() {
                    with alloc = alloc { work.push(t); }
                }
                with alloc = alloc { work.push(sig.output); }
            }
        };

        for &lib in own {
            let ck = checker_of(lib);
            if let Some(supers) = s.maps.supers.get(&lib) {
                for &(sup_lib, args) in supers.iter() {
                    f(sup_lib);
                    push_list(args, &mut work);
                }
            }
            if let Some(Some((_, ty))) = s.maps.aliases.get(&lib).copied() {
                with alloc = alloc { work.push(ty); }
            }
            if let Some(adt) = s.adts.get(&ck) {
                for field in adt.fields.iter() {
                    with alloc = alloc { work.push(field.ty); }
                }
            }
            if let Some(imp) = s.impls.get(&ck) {
                if let Some(tr) = imp.trait_ {
                    emit_ck(tr, f);
                }
                with alloc = alloc { work.push(imp.self_ty); }
                push_list(imp.trait_args.list(), &mut work);
                for &(_, mk) in imp.fns.iter() {
                    push_fn(mk, &mut work);
                }
            }
            if let Some(tr) = s.maps.traits.get(&lib) {
                for &(_, mk) in tr.fns.iter() {
                    push_fn(mk, &mut work);
                }
            }
            push_fn(ck, &mut work);
        }

        // Include any expanded type/trait aliases (aliases expand away into their target `PTy`).
        for &alias_lib in s.maps.aliases.keys().chain(s.maps.trait_aliases.keys()) {
            f(alias_lib);
        }

        // Bounded iterative walk over collected `PTy` nodes (Rule 18).
        let mut steps = 0usize;
        while let Some(ty) = work.pop() {
            steps += 1;
            if steps > 4096 {
                break;
            }
            let Ok(node) = view.node(ty) else { continue };
            match node {
                PNode::Adt(ck, args)
                | PNode::FnDef(ck, args)
                | PNode::Opaque(ck, args)
                | PNode::ExTrait(ck, args)
                | PNode::Alias { trait_: ck, args, .. } => {
                    emit_ck(ck, f);
                    push_list(args, &mut work);
                }
                PNode::ExProj { trait_: ck, args, term, .. } => {
                    emit_ck(ck, f);
                    push_list(args, &mut work);
                    with alloc = alloc { work.push(term); }
                }
                PNode::ExAuto(ck) | PNode::Foreign(ck) => emit_ck(ck, f),
                PNode::Tuple(l)
                | PNode::Record(_, l)
                | PNode::Union(l)
                | PNode::FnPtr(l, _)
                | PNode::Dynamic(l)
                | PNode::Closure { args: l, .. }
                | PNode::Coroutine { args: l, .. } => push_list(l, &mut work),
                PNode::Ref(_, t) | PNode::OutRef(t) | PNode::Ptr(_, t) | PNode::Slice(t) | PNode::ConstValue { ty: t, .. } => {
                    with alloc = alloc { work.push(t); }
                }
                PNode::Array(a, b) | PNode::Future(_, a, b) => {
                    with alloc = alloc { work.push(a); }
                    with alloc = alloc { work.push(b); }
                }
                PNode::Pat(t, l) => {
                    with alloc = alloc { work.push(t); }
                    push_list(l, &mut work);
                }
                PNode::Bool
                | PNode::Char
                | PNode::Int(_)
                | PNode::Uint(_)
                | PNode::Float(_)
                | PNode::Str
                | PNode::Never
                | PNode::Param(_)
                | PNode::Infer
                | PNode::Error
                | PNode::ConstParam(_) => {}
            }
        }
    }

    /// Why the store's last seed failed, taken.
    pub fn take_seed_error(&mut self) -> Option<super::tables::seeds::SeedError> {
        self.store.seed_error.take()
    }

    /// The wants the store made by lowering (heads.rs `Store::lowered`).
    pub fn lowered(&self) -> u32 {
        self.store.lowered
    }

    /// The fn whose head filed opaque type `key` (heads.rs `Store::opaques`), if it is one: an
    /// opaque's key is in no row of the key map, and its head is its fn's.
    pub fn opaque_fn(&self, key: blaze_typeck::ItemKey) -> Option<blaze_typeck::ItemKey> {
        // The default of a provided trait fn's `impl Trait` is that fn's (rpitit.rs `filed_as`).
        self.store.opaques.get(&super::rpitit::filed_as(&self.store, key)).map(|&(fn_, _)| fn_)
    }

    /// Every body of the program's own crate, in key order (free fns, then each container's
    /// fn members), each with where it is written.
    pub fn bodies<'a>(&self, alloc: Alloc<'a>) -> Covariant<'a, Vec<(BodyRef<'n>, Option<BodyAt>)>> {
        let listed = list_bodies(self.front.names, alloc);
        let mut out = Covariant::new(with alloc = alloc { Vec::with_capacity(listed.len()) }, alloc);
        for l in listed.iter() {
            with alloc = alloc { out.push((l.body, l.at)); }
        }
        out
    }

    /// [`ProjectWorld::bodies`] with each body's entry in its file's outline.
    pub fn listed<'a>(&self, alloc: Alloc<'a>) -> Covariant<'a, Vec<Listed<'n>>> {
        list_bodies(self.front.names, alloc)
    }

    /// [`ProjectWorld::listed`] holding what `listing` names (project_records.rs `Listing`):
    /// with `FnsAndInitializers`, each `const` and `static` initializer too.
    pub fn listed_with<'a>(&self, listing: super::project_records::Listing, alloc: Alloc<'a>) -> Covariant<'a, Vec<Listed<'n>>> {
        super::project_records::list_with(self.front.names, listing, alloc)
    }

    /// The program's own bodies by (file, item chain), made on the first call in the world's
    /// allocator and kept: each file that holds a body is outlined at most once per world.
    pub fn chains(&mut self) -> Result<&ByChain<'n>, ChainError<'n>> {
        let index = match self.by_chain.take() {
            Some(index) => index,
            None => self.index_with(&blaze_zir::item_chain)?,
        };
        Ok(self.by_chain.insert(index))
    }

    /// The unique body the command names by its file (the file's index in the program's own crate:
    /// an `At::File`'s, the items record's file row) and the chain of its outline entry
    /// (`blaze_zir::item_chain(&outline, item, text)`): one binary search in
    /// [`ProjectWorld::chains`]. `Ok(None)`: no body of that file has that chain.
    /// `Err(ChainError::Ambiguous { .. })`: multiple module mounts share that `(file, chain)`.
    pub fn body_by_chain(&mut self, file: u32, chain: ContentId) -> Result<Option<BodyRef<'n>>, ChainError<'n>> {
        self.chains()?.get(file, chain)
    }

    /// The body that declared a local item, when `key` is a body-local checker key. The
    /// enclosing key is kept with the local head while its body is lowered, so callers can
    /// attach facts of a body-local impl to the `BodyCheck` that publishes them.
    pub fn local_body(&self, key: blaze_typeck::ItemKey) -> Option<blaze_typeck::ItemKey> {
        self.store.locals.head(key).map(|head| head.enclosing)
    }

    /// The body's checker key, including a member's filed key rather than its container's.
    /// A member returns `None` until its container has filed that member; this does no work.
    pub fn body_key(&self, body: BodyRef<'n>) -> Option<blaze_typeck::ItemKey> {
        match body {
            BodyRef::Free(lib) => Some(checker_of(lib)),
            BodyRef::Member { container, kind, name, .. } => self.front.keys.filed_member(checker_of(container), kind, name),
        }
    }

    /// The body index made with `chain` as the chain function, not kept: the seam
    /// [`ProjectWorld::chains`] fills with `blaze_zir::item_chain`, and a test with a
    /// planted bug.
    pub fn index_with(&self, chain: ChainOf<'_>) -> Result<ByChain<'n>, ChainError<'n>> {
        let listed = list_bodies(self.front.names, self.alloc);
        index_by_chain(self.front.names, &listed, chain, self.alloc)
    }

    /// Replays `Question::Attrs(item)` against this world's stored heads through
    /// `blaze_typeck::replay` so the digest matches `Reads::attrs` identically.
    pub fn attrs_holds(&self, item: blaze_typeck::ItemKey, answer: u64, alloc: Alloc<'_>) -> bool {
        let mut rows = blaze_own::Soa::with_capacity_in(1, alloc);
        rows.push((blaze_typeck::Question::Attrs(item), answer));
        let kept = blaze_typeck::ReadList { rows };
        let empty_tys = blaze_typeck::PortableTys::new_in(alloc);
        let view = blaze_typeck::BodyView {
            owner: item,
            edition: blaze_typeck::Edition::E2024,
            blaze_edition: None,
            params: &[],
            root: blaze_typeck::ExprId(0),
            exprs: &[],
            expr_ranges: &[],
            pats: &[],
            pat_ranges: &[],
            stmts: &[],
            expr_lists: &[],
            pat_lists: &[],
            stmt_lists: &[],
            arms: &[],
            field_inits: &[],
            field_pats: &[],
            paths: &[],
            segments: &[],
            segment_ranges: &[],
            types: empty_tys.view(),
            type_lists: &[],
            type_list_ranges: &[],
            method_name_ranges: &[],
            opt_types: &[],
            fmt_uses: &[],
            coroutine: None,
            super_lets: &[],
            fn_mode: blaze_zir::FnMode::Exec,
            source_exprs: &[],
            source_pats: &[],
            ghost_lets: &[],
            ghost_blocks: &[],
            proof_blocks: &[],
            decreases: &[],
            recommends: &[],
            asm_pieces: &[],
            asm_operands: &[],
            asm_clobbers: &[],
            asm_text: "",
            call_arg_ints: &[],
            legacy_args: &[],
            unsafe_blocks: &[],
            synthetic_matches: &[],
            expr_editions: &[],
            pat_editions: &[],
            record_expr_schemas: &[],
            closure_param_regions: &[],
            loop_marks: &[],
            for_indices_loops: &[],
            mut_method_bases: &[],
            requires: &[],
            ensures: &[],
            ensures_ret: None,
            region_stmts: &[],
            with_stmts: &[],
            with_blocks: &[],
            pat_regions: &[],
            expr_regions: &[],
        };
        let asked = core::cell::RefCell::new(std::vec::Vec::new_in(std::alloc::Global));
        let asked_gaps = core::cell::RefCell::new(std::vec::Vec::new_in(std::alloc::Global));
        matches!(
            super::world_items::ctor_world(
                self.front.names,
                &self.front.keys,
                &self.front.index,
                &self.store,
                self.buckets.as_ref(),
                item,
                &asked,
                &asked_gaps,
                |world| blaze_typeck::replay(world, &view, &kept, alloc),
            ),
            Ok(Ok(blaze_typeck::Replay::Holds))
        )
    }

    /// Checks one body: lowered, its heads made (an array length's constant evaluated as met),
    /// then checked over the command's records.
    ///
    /// It takes the production path for an auto-trait goal of an async block's future that
    /// fails only on the check's superset interior (`Stalls::Decide`, as `check_borrows`, which
    /// `blaze check` runs: tables/task.rs): the goal is stalled, each block's witness lowered and
    /// the goal decided on the exact interior (borrows.rs `witness_and_decide`). A harness on
    /// another path than the command's is how "works in a harness" and "the command does it"
    /// came apart before.
    pub fn check<'a>(&mut self, body: BodyRef<'n>, alloc: Alloc<'a>) -> BodyVerdict<'a> {
        let mut reads = guard(Vec::new(), alloc);
        let mut decision: Option<super::stalled_goals::Decision<'a>> = None;
        let mut verdict = self.check_then(body, super::stalled_goals::Stalls::Decide, alloc, |r, lowered, done| {
            decision = Some(super::borrows::witness_and_decide(r, lowered, done, &mut ExtendScratch(&mut reads.0, alloc), alloc));
        });
        // What the witness lowering and the decision read, in the body's read list (rule 21).
        super::borrow_reads::file_borrow_reads(&mut verdict, &reads.0, alloc);
        if let Some(decision) = decision {
            decision.file(&mut verdict);
        }
        verdict
    }

    /// [`ProjectWorld::check`], then `then` over the records, the lowered body and its
    /// `Checked` record when the check finished (front2/borrows.rs `check_borrows`: the move
    /// and borrow check takes both, so nothing is lowered or type checked twice).
    ///
    /// `stalls`: what the check does with an auto-trait goal of an async block's future that
    /// fails only on its superset interior (front2 stalled_goals.rs): `Decide` only for a `then`
    /// that decides every stalled row (`check_borrows`).
    pub(super) fn check_then<'a, F>(&mut self, body: BodyRef<'n>, stalls: super::stalled_goals::Stalls, alloc: Alloc<'a>, then: F) -> BodyVerdict<'a>
    where
        F: FnOnce(&mut Records<'_, 'n, S>, &Body<'n>, &blaze_typeck::Checked<'static>),
    {
        // One body's shared-goal hits at a time: a task that checks several bodies (a body and
        // its local fns, tables/task.rs) sums them itself; an early return below must not
        // leave the body before's to be counted again.
        self.store.goal_hits.clear();
        let mut verdict = BodyVerdict {
            diagnostics: Covariant::new(Vec::new(), alloc),
            effect_witnesses: Covariant::new(Vec::new(), alloc),
            findings: Covariant::new(Vec::new(), alloc),
            undecided: Covariant::new(Vec::new(), alloc),
            gaps: Covariant::new(Vec::new(), alloc),
            refused: None,
            reads: None,
            facts: Ok(BodyReads::not_checked(alloc)),
            typed: None,
        };
        let prepared = self.prepared;
        let mut r = Records {
            names: self.front.names,
            keys: &mut self.front.keys,
            index: &self.front.index,
            store: &mut self.store,
            buckets: &mut self.buckets,
            order: BuildOrder::AsAsked,
            consts: Some((&mut self.consts, prepared)),
        };
        let cost = r.store.cost;
        let lowering = Cost::enter(cost, Part::Lower);
        // Boxed, lowered in a frame of its own: this frame stays on the stack under the whole
        // check (blaze-int notes t29 overflow-bt4.txt: 27,728 bytes).
        let mut lowered = match lower_boxed(&mut r, prepared, body, alloc) {
            Ok(b) => b,
            // A required anonymous body's check can stop on a world gap. That is an
            // unanswered input to this body, not a refusal of the constant itself. Keep the
            // typed gap at the outer body's boundary so the caller can make the same progress
            // decision it would have made if the gap had been reached directly.
            Err(Refused::Length(super::consts::ConstFail::RequiredBody {
                cause: super::consts::RequiredBodyCause::Check(CheckFail::Gap { gaps, .. }),
                ..
            })) => {
                with alloc = alloc { verdict.gaps.extend_from_iter(gaps); }
                return verdict;
            }
            // A macro's own error at a call (`include_str!` of a missing file, `compile_error!`,
            // an unset `env!`: body.rs `call_error`): the program's error there, as rustc
            // reports it, never a refusal. rustc gives these errors no code. `reads` stays
            // `None`: the check did not run, so no certificate stands on it.
            Err(Refused::Lower(BodyError::Calls { errors, .. })) => {
                for e in errors.iter() {
                    with alloc = alloc {
                        let mut text = Covariant::new(String::new(), alloc);
                        text.push_str("the call of `");
                        text.push_str(&e.path);
                        text.push_str("!`: ");
                        text.push_str(&e.why);
                        verdict.diagnostics.push(BodyDiagnostic { code: "", text, start: e.at.start, end: e.at.end, notes: Covariant::new(Vec::new(), alloc) });
                    }
                }
                verdict.diagnostics.sort_by_key(|d| (d.start, d.end, d.code));
                return verdict;
            }
            // A body whose lowering found only errors of the program's TEXT (blaze-zir
            // `DiagKind`: a syntax error, `break` outside a loop, ..): the program's errors
            // there, never a refusal ([`lowering_errors`]). A lowering with any other finding
            // (a construct not lowered yet, a macro call not taken, the fn cfg'd out) stays a
            // refusal. As above, `reads` stays `None`.
            Err(Refused::Lower(BodyError::Lowered { findings, .. })) if findings.iter().all(|f| matches!(
                f, super::body::BodyFinding::Diag { .. } | super::body::BodyFinding::PointerRow { .. }
            )) => {
                with alloc = alloc { lowering_errors(&findings, &mut verdict); }
                return verdict;
            }
            Err(why) => {
                verdict.refused = Some(why);
                return verdict;
            }
        };
        drop(lowering);
        if !lowered.typeck.inline_fors.is_empty() {
            if let Err(err) = super::inline_for::expand_concrete_body(&mut r, prepared, &mut lowered) {
                match err {
                    CheckFail::Diags { owner, diags, filed } => {
                        with alloc = alloc { check_diagnostics(&r, &lowered, owner, &diags, &filed, &mut verdict); }
                    }
                    CheckFail::Gap { gaps, .. } => {
                        for g in gaps {
                            with alloc = alloc { verdict.gaps.push(g); }
                        }
                    }
                    CheckFail::InlineFor { at, why, .. } => {
                        with alloc = alloc {
                            verdict.diagnostics.push(BodyDiagnostic {
                                code: "E0277",
                                text: Covariant::new(String::from_str(why), alloc),
                                start: at.start,
                                end: at.end,
                                notes: Covariant::new(Vec::new(), alloc),
                            });
                        }
                    }
                    other => verdict.refused = Some(Refused::Check(other)),
                }
                verdict.diagnostics.sort_by_key(|d| (d.start, d.end, d.code));
                return verdict;
            }
        }
        let spell = match Spelling::of_body(&lowered) {
            Ok(s) => s,
            Err(why) => {
                verdict.refused = Some(Refused::Spell(why));
                return verdict;
            }
        };
        // The read list as facts (front2 reads.rs), for every outcome: the list of the run
        // that finished, or the questions of the last round of a check that stopped.
        let module = checker_of(lowered.module);
        // Its paths and segments only (the check below makes records into `r.store.tys`, so
        // no view of it is held here); a type read through this view is refused, never wrong.
        let written = lowered.typeck.view(blaze_typeck::PTys::EMPTY);
        let mut asked = Asked::new_in(alloc);
        let rounds = Cost::enter(cost, Part::Rounds);
        let checked = {
            let scope = lowered.scope(&spell);
            super::body_reads::check_body_filed_as(&mut r, &*lowered, &scope, None, Some(&mut asked), stalls)
        };
        drop(rounds);
        let _reads = Cost::enter(cost, Part::Reads);
        // The buckets as the check left them: what each impl question read, per crate, kept to
        // the crates the body sees (its check world's, `Reveal::InBody`: buckets.rs `Seen`).
        let seen = super::buckets::Seen::of_checked_body(r.names, lowered.module).map_err(ReadsError::Unseen);
        let buckets = r.buckets.as_ref();
        let whole = |list: &blaze_typeck::ReadList<'_>| -> Result<BodyReads<'a>, ReadsError> {
            let buckets = match buckets {
                Some(b) => Some((b, seen?)),
                None => None,
            };
            let rows = super::reads::facts_with_buckets(list.questions(), Some(list.rows.column::<1>()), module, written.paths, written.segments, buckets, alloc)?;
            Ok(BodyReads { rows, reach: Reach::Whole })
        };
        verdict.facts = match (&checked, &asked.finished) {
            (Ok((_, filed)), _) => whole(&filed.reads.body),
            (Err(_), Some(list)) => whole(list),
            (Err(_), None) => match buckets {
                Some(b) => seen.and_then(|seen| super::reads::facts_with_buckets(&asked.questions, None, module, written.paths, written.segments, Some((b, seen)), alloc)),
                None => super::reads::facts_with_buckets(&asked.questions, None, module, written.paths, written.segments, None, alloc),
            }
            .map(|rows| BodyReads { rows, reach: Reach::Asked }),
        };
        if let Ok((_, filed)) = &checked {
            super::borrow_reads::file_borrow_reads(&mut verdict, &filed.reads.defaults, alloc);
        }
        if let Ok(list) = &verdict.facts {
            if list.reach == Reach::Whole && matches!(checked, Ok(_) | Err(CheckFail::Diags { .. })) {
                verdict.reads = Some(list.digest(alloc));
            }
        }
        match checked {
            Ok((mut done, _)) => {
                for d in done.diags.iter() {
                    let about = super::check::diag_about(&r, &spell, done.types.view(), &written, d, &done.why);
                    with alloc = alloc {
                        verdict.diagnostics.push(BodyDiagnostic {
                            code: d.code.code(),
                            text: Covariant::new(String::from_str(&about), alloc),
                            start: d.at.start,
                            end: d.at.end,
                            notes: Covariant::new(Vec::new(), alloc),
                        });
                    }
                }
                // Release the spelling table's borrowed text before publishing mutates the body.
                drop(spell);
                for f in done.findings.iter() {
                    with alloc = alloc { verdict.findings.push(lint_finding(&r, f)); }
                }
                for u in done.undecided.iter() {
                    let at = u.at();
                    let text = match *u {
                        blaze_typeck::Undecided::TargetFeatureCall { callee, .. } => {
                            format_covariant(alloc, format_args!("the call of `{}` is not checked for `unsafe`", super::check::item_shown(&r, callee)))
                        }
                    };
                    with alloc = alloc { verdict.undecided.push(BodyUndecided { cause: u.says(), text, start: at.start, end: at.end }); }
                }
                if done.diags.is_empty() {
                    // Keep the full type verdict and reads above. Runtime effects,
                    // borrows and the executable cache must see the same dense IDs.
                    match super::program::publish_exec(&mut lowered, &mut done, r.store.tys.alloc()) {
                        Ok(true) => check_contracts(&mut r, prepared, &lowered, &done, &mut verdict, alloc),
                        Ok(false) => {}
                        Err(error) => {
                            verdict.refused = Some(Refused::Check(error));
                            return verdict;
                        }
                    }
                }
                then(&mut r, &*lowered, &done);
            }
            Err(CheckFail::Diags { owner, diags, filed }) => {
                with alloc = alloc { check_diagnostics(&r, &lowered, owner, &diags, &filed, &mut verdict); }
            }
            Err(CheckFail::Gap { gaps, .. }) => {
                for g in gaps {
                    with alloc = alloc { verdict.gaps.push(g); }
                }
            }
            Err(other) => verdict.refused = Some(Refused::Check(other)),
        }
        verdict.diagnostics.sort_by_key(|d| (d.start, d.end, d.code));
        verdict
    }

    /// Rebuilds the lowering and the store facts a clean checked record's consumers need,
    /// without running the root body's type check. The caller has verified the record's
    /// identity and type-read certificate against this world's inputs.
    pub(super) fn check_from_checked_then<'a, F>(&mut self, body: BodyRef<'n>, checked: &blaze_typeck::Checked<'_>, alloc: Alloc<'a>, then: F) -> Option<BodyVerdict<'a>>
    where
        F: FnOnce(&mut Records<'_, 'n, S>, &Body<'n>, &blaze_typeck::Checked<'_>),
    {
        self.store.goal_hits.clear();
        // Use the canonical encoder's cleanliness gate, including `why`, stalled goals and
        // undecided safety checks. A saved type record alone is no proof of safety effects.
        let typed = blaze_typeck::checked_record::encode(checked, alloc).ok()?;
        let prepared = self.prepared;
        let mut r = Records {
            names: self.front.names,
            keys: &mut self.front.keys,
            index: &self.front.index,
            store: &mut self.store,
            buckets: &mut self.buckets,
            order: BuildOrder::AsAsked,
            consts: Some((&mut self.consts, prepared)),
        };
        let lowering = Cost::enter(r.store.cost, Part::Lower);
        // Lower through the ordinary path: it files owner/container head regions, local
        // items and record defaults even when the root type check is reused.
        let mut lowered = lower_boxed(&mut r, prepared, body, alloc).ok()?;
        drop(lowering);
        // These forms are rewritten by type checking. Their saved expression/type indices
        // do not describe the original lowering, even if its table lengths happen to match.
        if !lowered.typeck.inline_fors.is_empty()
            || !lowered.typeck.const_gaps.is_empty()
            || !lowered.type_misses.is_empty()
            || r.store.type_misses.contains_key(&lowered.owner)
            || !blaze_typeck::project_owned_body(&mut lowered.typeck, r.store.tys.alloc())
            || checked.expr_ty.len() != lowered.typeck.exprs.len()
            || checked.pat_ty.len() != lowered.typeck.pats.len()
            || checked.local_ty.len() != lowered.typeck.pats.len()
        {
            return None;
        }
        let view = lowered.lowered.view();
        let _spell = Spelling::of(&view).ok()?;
        // Canonical records omit `inferred_output`. A fresh store with a return-type hole
        // must check the body to fill it; a live Checked can still supply the missing fact.
        if let Some(output) = checked.inferred_output {
            r.store.file_inferred_output(lowered.owner, checked.types.view(), output)?;
        } else if r.store.has_unresolved_inferred_output(lowered.owner) {
            return None;
        }
        // Type checking normally materializes callee heads. The effect driver's early
        // exit inspects their parameter bounds, so an absent head must never look unmarked.
        // Borrow checking (`gather_callees_and_seeds`) also reads the heads and regions of
        // `PNode::FnDef(key, _)` value items (e.g. `unwrap_or_else(PoisonError::into_inner)`)
        // and callable `Def::Static`/`Def::Const` items; a member key whose container has not
        // been materialized in this fresh world has no `r.keys.origin(key)` entry yet, so fall
        // back to a full check whenever any such item head cannot be ensured.
        let mut ensure_or_bail = |key: blaze_typeck::ItemKey| -> bool {
            if !r.store.fns.contains_key(&key) && !r.store.ctors.contains_key(&key) {
                if ensure_effect_item(&mut r, key).is_err() {
                    return false;
                }
                if !r.store.fns.contains_key(&key) && !r.store.ctors.contains_key(&key) {
                    return false;
                }
            }
            true
        };
        for &callee in checked.callees.column::<1>() {
            if !ensure_or_bail(callee) {
                return None;
            }
        }
        let mut has_value_callable = false;
        for node in checked.types.view().nodes() {
            if let blaze_typeck::PNode::FnDef(key, _) = *node {
                if !ensure_or_bail(key) {
                    return None;
                }
            } else if matches!(*node, blaze_typeck::PNode::FnPtr(..) | blaze_typeck::PNode::Dynamic(_)) {
                has_value_callable = true;
            }
        }
        if has_value_callable {
            for &def in checked.expr_defs.column::<1>() {
                if let blaze_typeck::Def::Static(key, _) | blaze_typeck::Def::Const(key) = def {
                    if !ensure_or_bail(key) {
                        return None;
                    }
                }
            }
        }
        // Match check_body_filed_as's post-check filing, so subsequent bodies see this
        // owner's opaque definitions, coroutine interiors and foreign closure signatures.
        super::opaque_auto::file(&mut r, &lowered, checked).ok()?;
        let mut verdict = BodyVerdict {
            diagnostics: Covariant::new(Vec::new(), alloc),
            effect_witnesses: Covariant::new(Vec::new(), alloc),
            findings: Covariant::new(Vec::new(), alloc),
            undecided: Covariant::new(Vec::new(), alloc),
            gaps: Covariant::new(Vec::new(), alloc),
            refused: None,
            reads: None,
            // The canonical record omits the type check's reads. The borrow reads will be
            // filed here, but cannot certify the body alone: the caller keeps its type facts.
            facts: Ok(BodyReads::not_checked(alloc)),
            typed: Some(Ok(typed)),
        };
        for finding in checked.findings.iter() {
            with alloc = alloc { verdict.findings.push(lint_finding(&r, finding)); }
        }
        check_contracts(&mut r, prepared, &lowered, checked, &mut verdict, alloc);
        then(&mut r, &lowered, checked);
        verdict.diagnostics.sort_by_key(|d| (d.start, d.end, d.code));
        Some(verdict)
    }
}

/// A bodyless method's defaults can fail while checking another item. Its
/// ranges belong to the declaration. Anchor the verdict at the caller's
/// start and keep the declaration and expansion location in the message.
fn check_diagnostics<'a, 'n, S: NamesSource<'n>>(
    r: &Records<'_, 'n, S>, body: &Body<'_>, owner: Ck,
    diags: &[(blaze_typeck::DiagCode, blaze_typeck::Range, std::boxed::Box<str>)],
    filed: &[super::expansion_origin::Filed], verdict: &mut BodyVerdict<'a>,
) using alloc: Alloc<'a> {
    let declaration = (owner != body.owner).then(|| super::check::item_shown(r, owner));
    let file_start = declaration.as_ref().and_then(|_| {
        let head = r.store.fns.get(&owner)?;
        let place = r.names.place_of(head.lib)?;
        let (blaze_scope::resolve::At::File(file), start) = r.names.item_start(head.lib)? else { return None };
        let offset = if head.container.is_some() {
            every_body::offset_in(r.names.text_of(head.lib)?.text, head.text)?
        } else {
            0
        };
        Some((r.names.file_shown(place.krate, file)?, start.checked_add(offset)?))
    });
    for (i, (code, at, about)) in diags.iter().enumerate() {
        let (start, end, mut text) = match &declaration {
            None => (at.start, at.end, Covariant::new(String::from_str(about), alloc)),
            Some(name) => {
                let text = match file_start {
                    Some((path, base)) => format_covariant(alloc, format_args!(
                        "{about}\n  declared in `{name}` at {path} bytes {}..{}",
                        u64::from(base) + u64::from(at.start), u64::from(base) + u64::from(at.end),
                    )),
                    None => format_covariant(alloc, format_args!(
                        "{about}\n  declared in `{name}` at item bytes {}..{}", at.start, at.end,
                    )),
                };
                (0, 0, text)
            }
        };
        if let Some(place) = filed.get(i).filter(|p| !matches!(p, super::expansion_origin::Filed::Own)) {
            blaze_own::text::format_into(&mut text, format_args!("\n  {place}"));
        }
        verdict.diagnostics.push(BodyDiagnostic {
            code: code.code(), text, start, end, notes: Covariant::new(Vec::new(), alloc),
        });
    }
}

/// A typed lint's finding with its words, each item named by its path (rule 19).
fn lint_finding<'a, 'n, S: NamesSource<'n>>(r: &Records<'_, 'n, S>, f: &blaze_typeck::TypedFinding) -> BodyLintFinding<'a> using alloc: Alloc<'a> {
    let at = f.at();
    let mut text = Covariant::new(String::new(), alloc);
    let show_item = |text: &mut Covariant<'a, String>, k: blaze_typeck::ItemKey| {
        let shown = super::item_shown::ItemShown::of_in(r.names, &*r.keys, r.store, k);
        text.push_str("`");
        match shown.path() {
            Some(path) => text.push_str(path),
            None => text.push_str(&shown.boxed()),
        }
        text.push_str("`");
    };
    match *f {
        blaze_typeck::TypedFinding::WildcardEnumMatch { enum_adt, .. } => {
            text.push_str("name the variants of ");
            show_item(&mut text, enum_adt);
            text.push_str(" explicitly so adding a variant requires updating this match");
        }
        blaze_typeck::TypedFinding::ArgsInline { misuse, adt, .. } => {
            show_item(&mut text, adt);
            text.push_str(" is an options struct (`#[blaze::args]`), a call's named arguments and nothing else: it ");
            text.push_str(misuse.says());
        }
        // rustc's words for `unsafe_op_in_unsafe_fn` (edition 2024).
        blaze_typeck::TypedFinding::UnsafeOpInUnsafeFn { op, .. } => {
            text.push_str(&super::check::unsafe_op_shown(r, op));
            text.push_str(" is unsafe and requires unsafe block (the body of an `unsafe fn` is no unsafe block in edition 2024)");
        }
        blaze_typeck::TypedFinding::Cost { violation, declared, actual, declared_sync, actual_sync, loop_depth, callee, .. } => {
            use core::fmt::Write as _;
            use blaze_typeck::CostViolation as V;
            match violation {
                V::MalformedContract => {
                    text.push_str(
                        "malformed or duplicate `#[blaze::cost(..)]` contract: expected a complexity class \
                         (`O(1)`, `amortized O(1)`, `O(log n)`, `O(n)`, `O(n log n)`, `O(n^2)`), optional \
                         `space = <class>`, optional sync mark (`lock_free` | `atomic` | `locks`), and optional \
                         `trusted = \"<reason>\"`",
                    );
                }
                V::MalformedLoopMark => {
                    text.push_str(
                        "malformed or duplicate `#[blaze::cost(..)]` loop mark: expected `bounded`, `amortized`, \
                         or `reset` (each optionally with `= \"<reason>\"`)",
                    );
                }
                V::LoopExceedsBudget => {
                    let _ = write!(
                        text,
                        "loop at depth {loop_depth} has time cost {}, exceeding declared `#[blaze::cost({})]`; \
                         mark the loop `#[blaze::cost(bounded)]` or `#[blaze::cost(amortized)]`, or widen the contract",
                        actual.name(),
                        declared.name(),
                    );
                }
                V::CallExceedsBudget => {
                    text.push_str("call to ");
                    match callee {
                        Some(k) => show_item(&mut text, k),
                        None => text.push_str("callee"),
                    }
                    let _ = write!(
                        text,
                        " at loop depth {loop_depth} has effective time cost {}, exceeding declared `#[blaze::cost({})]`; \
                         mark the loop `#[blaze::cost(bounded)]` or `#[blaze::cost(amortized)]`, replace the callee, or widen the contract",
                        actual.name(),
                        declared.name(),
                    );
                }
                V::DirectRecursion => {
                    text.push_str("direct recursive call to ");
                    match callee {
                        Some(k) => show_item(&mut text, k),
                        None => text.push_str("self"),
                    }
                    let _ = write!(
                        text,
                        " is not proven within declared `#[blaze::cost({})]`; \
                         convert to a bounded loop, widen the contract, or annotate `trusted = \"<reason>\"`",
                        declared.name(),
                    );
                }
                V::SpaceExceedsBudget => {
                    text.push_str("call to ");
                    match callee {
                        Some(k) => show_item(&mut text, k),
                        None => text.push_str("callee"),
                    }
                    let _ = write!(
                        text,
                        " at space-loop depth {loop_depth} has effective space cost {}, exceeding declared `space = {}`; \
                         mark the loop `#[blaze::cost(reset)]` or `#[blaze::cost(bounded)]`, replace the callee, or widen the space bound",
                        actual.name(),
                        declared.name(),
                    );
                }
                V::SyncExceedsBudget => {
                    text.push_str("call to ");
                    match callee {
                        Some(k) => show_item(&mut text, k),
                        None => text.push_str("callee"),
                    }
                    let _ = write!(
                        text,
                        " has synchronization cost `{}`, exceeding declared `{}`; \
                         replace the callee with a `{}` operation or widen the sync contract",
                        actual_sync.name(),
                        declared_sync.name(),
                        declared_sync.name(),
                    );
                }
                V::LockInLoop => {
                    text.push_str("call to ");
                    match callee {
                        Some(k) => show_item(&mut text, k),
                        None => text.push_str("callee"),
                    }
                    let _ = write!(
                        text,
                        " acquires a lock (`{}`) inside a loop at depth {loop_depth}; \
                         hoist the lock outside the loop, mark the loop `#[blaze::cost(bounded)]`, or declare `locks` on this function",
                        actual_sync.name(),
                    );
                }
            }
        }
        blaze_typeck::TypedFinding::CapabilityInSansIo { adt, capability, via_adt, borrowed, .. } => {
            show_item(&mut text, adt);
            text.push_str(" is defined in `#![blaze::sans_io]` and ");
            if borrowed {
                text.push_str("borrows");
            } else {
                text.push_str("stores");
            }
            text.push_str(" `#[blaze::capability]` type ");
            show_item(&mut text, capability);
            if let Some(via) = via_adt {
                text.push_str(" transitively through ");
                show_item(&mut text, via);
            }
            text.push_str(": pass capabilities as method arguments instead of storing them in sans-IO data");
        }
        blaze_typeck::TypedFinding::LocalBorrowAcrossDo { .. } => {
            text.push_str(
                "local variable is borrowed across a `.do` suspension point: \
                 move owned values or arena-allocated data across `.do` so the compiled state machine remains movable without `Pin`",
            );
        }
        blaze_typeck::TypedFinding::SuspendInSansIo { owner, .. } => {
            show_item(&mut text, owner);
            text.push_str(
                " is inside `#![blaze::sans_io]` and cannot suspend via `.do`: \
                 sans-IO cores must return requests synchronously for a `#![blaze::driver]` to execute",
            );
        }
        blaze_typeck::TypedFinding::CoarseKeyInItemQuery { func, param_index, coarse_adt, via_adt, borrowed, .. } => {
            use core::fmt::Write as _;
            show_item(&mut text, func);
            let _ = write!(text, " is marked `#[blaze::item_query]` and parameter #{param_index} ");
            if borrowed {
                text.push_str("borrows");
            } else {
                text.push_str("takes");
            }
            text.push_str(" `#[blaze::coarse_key]` type ");
            show_item(&mut text, coarse_adt);
            if let Some(via) = via_adt {
                text.push_str(" transitively through ");
                show_item(&mut text, via);
            }
            text.push_str(": pass an item-grained key instead of a coarse crate/file container");
        }
        blaze_typeck::TypedFinding::PodInvariant { adt, kind, violation, .. } => {
            use core::fmt::Write as _;
            show_item(&mut text, adt);
            text.push_str(" violates `#[blaze::");
            match kind {
                blaze_typeck::PodAttrKind::Pod => text.push_str("pod"),
                blaze_typeck::PodAttrKind::Zeroable => text.push_str("zeroable"),
            }
            let _ = write!(text, "]`: {violation}");
        }
    }
    BodyLintFinding { lint: f.lint(), text, start: at.start, end: at.end }
}

#[test]
fn local_non_exhaustive_enum_requires_named_variants() {
    use crate::crates::{Inputs, Toolchain, UserCrate};
    use super::reads::FactKind;

    let source = r#"#![feature(no_core, lang_items)]
        #![no_core]
        #[lang = "sized"] trait Sized {}
        #[lang = "copy"] trait Copy {}
        mod model {
            #[non_exhaustive]
            pub enum State { Ready, Busy }
        }
        fn ready(s: model::State) -> bool {
            match s { model::State::Ready => true, _ => false }
        }
    "#;
    let alloc = blaze_own::testing::heap().alloc();
    let tc = Toolchain::none(alloc);
    let root = "/states/src/lib.rs";
    let files = [(root.to_owned(), source.to_owned())];
    let user = UserCrate {
        name: "states", dir: "/states/", root, files: &files,
        edition: crate::must_ok(edition::PackageEdition::of_manifest("2024"), "edition"),
        panic: blaze_build::Panic::Abort,
    };
    let inputs = crate::must_ok(Inputs::new(&user, &tc), "inputs");
    let crates = inputs.crates();
    let names = crate::must_ok(inputs.resolve(&crates, blaze_own::testing::bump()), "resolve names");
    let sources = [SourceFile { path: "src/lib.rs", text: source }];
    let frame = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "frame");
    let mut world = crate::must_ok(ProjectWorld::new(&names, &frame, &sources, alloc), "project world");
    let named = |name: &str| {
        crate::must_some(
            names.items(0).find_map(|(k, _, _)| (names.item_text(k)?.name == Some(name)).then_some(k)),
            name,
        )
    };
    let ready = named("ready");
    let state = checker_of(named("State"));
    let verdict = world.check(BodyRef::Free(ready), alloc);
    assert!(verdict.is_clean(), "{verdict:?}");
    assert!(crate::must_some(world.store.adts.get(&state), "enum head").non_exhaustive);
    // Only the attribute bit triggers the ownership read. Its local answer keeps the finding.
    let facts = crate::must_ok(verdict.facts.as_ref(), "body facts");
    for kind in [FactKind::Attrs, FactKind::SameCrate] {
        assert!(facts.about(kind, state.0).any(|read| read.answer.is_some()), "{kind:?}");
    }
    assert_eq!(verdict.findings.len(), 1, "{verdict:?}");
    let finding = crate::must_some(verdict.findings.first(), "wildcard finding");
    assert_eq!(finding.lint, "wildcard-enum-match");
    assert!(finding.text.contains("model::State`"), "{finding:?}");
    let item = crate::must_some(names.item_text(ready), "ready source").text;
    let start = blaze_own::blaze_int::idx(finding.start);
    let end = blaze_own::blaze_int::idx(finding.end);
    assert_eq!(item.get(start..end), Some("_"));
}

/// Lowers `body` by [`lower_made`] (each head and constant its lowering needs made first); a
/// member's container head is made first, each constant an array length in it names
/// evaluated, at most [`MOST_LENS`] of them.
/// [`lower`], boxed in `alloc` in a frame of its own ([`ProjectWorld::check_then`]'s frame
/// holds the box's two words, not the body).
#[inline(never)]
fn lower_boxed<'n, 'a, S: NamesSource<'n>>(r: &mut Records<'_, 'n, S>, prepared: &Prepares<'n>, body: BodyRef<'n>, alloc: Alloc<'a>) -> Result<Covariant<'a, CapBox<Body<'n>>>, Refused> {
    let body = lower(r, prepared, body)?;
    Ok(Covariant::new(with alloc = alloc { CapBox::new(body) }, alloc))
}

const _: () = assert!(core::mem::size_of::<Covariant<'static, CapBox<Body<'static>>>>() == 2 * core::mem::size_of::<usize>());

fn lower<'n, S: NamesSource<'n>>(r: &mut Records<'_, 'n, S>, prepared: &Prepares<'n>, body: BodyRef<'n>) -> Result<Body<'n>, Refused> {
    let target = match body {
        BodyRef::Free(lib) => LowerTarget::Free(lib),
        BodyRef::Member { container, is_trait, kind, name } => {
            // One want, with each constant its heads' array lengths name evaluated, at most
            // `MOST_LENS` of them.
            let made = |r: &mut Records<'_, 'n, S>, w: Want| -> Result<(), Refused> {
                let mut lens = 0;
                loop {
                    match r.store.ensure(r.names, r.keys, w) {
                        Ok(()) => return Ok(()),
                        Err(error) => {
                            let Some(c) = error.need_const() else { return Err(Refused::Container(error)) };
                            if lens >= MOST_LENS {
                                return Err(Refused::Lengths);
                            }
                            lens += 1;
                            eval_len(r, c).map_err(Refused::Length)?;
                        }
                    }
                }
            };
            let wants: &[Want] = if is_trait { &[Want::Head(container), Want::Members(container)] } else { &[Want::Impl(container)] };
            for &w in wants {
                made(&mut *r, w)?;
            }
            let k = r.keys.filed_member(checker_of(container), kind, name).ok_or(Refused::MemberNotFiled)?;
            // An impl's fn's signature is its own want (heads.rs `Want::MemberFn`), never made
            // with its impl's head; its own refusal is its `fn_gaps` row, read just below. An
            // impl's `const` is made with its impl's head (heads/member_fn.rs `member_head_want`).
            if !is_trait && kind == MemberKind::Fn {
                made(&mut *r, Want::MemberFn(container, k))?;
            }
            if r.store.fn_gaps.get(&k).is_some() {
                return Err(Refused::MemberHead(k));
            }
            LowerTarget::Member(k)
        }
    };
    match lower_made(r, prepared, target) {
        Ok(body) => Ok(body),
        Err(BodyError::NoBody(_)) => Err(Refused::NoBody),
        // The evaluator's refusal of a constant a length names: this module's class for it.
        Err(BodyError::Const { error, .. }) => Err(Refused::Length(*error)),
        Err(e) => Err(Refused::Lower(e)),
    }
}

/// The code a body's text-does-not-parse error is filed under: blaze's code of a syntax error.
/// blaze-cli engine_bodies.rs `found_of` files a diagnostic of this code as its `SYNTAX` error
/// with the PARSER's own words ("expected expression"), found where the lowering's diagnostic
/// is, in the entry's text parsed once more for that body alone: the lowering's `Diag` keeps
/// the kind and place, not the parser's message.
pub const SYNTAX_CODE: &str = "syntax";

/// The program's errors of a body whose lowering found only text or pointer row errors,
/// filed in `verdict` sorted by place. A syntax error first: ONE error,
/// the first in the text, as the parser's recovery makes whatever follows it (a second
/// diagnostic after a parse error is the recovery's, not the program's). Without one, each
/// diagnostic is its own error, with rustc's code where rustc has one and its words. Every
/// kind is named here (no `_`), so a new kind of the lowering is decided, never swept in.
fn lowering_errors<'a>(findings: &[super::body::BodyFinding], verdict: &mut BodyVerdict<'a>) using alloc: Alloc<'a> {
    use blaze_zir::body::form::DiagKind as K;
    use super::body::BodyFinding;
    let diags = || findings.iter().filter_map(|f| match f {
        BodyFinding::Diag { kind, range } => Some((*kind, *range)),
        BodyFinding::Macro { .. } | BodyFinding::Unhandled { .. } | BodyFinding::PointerRow { .. } | BodyFinding::CfgOut => None,
    });
    let push = |verdict: &mut BodyVerdict<'a>, code: &'static str, text: Covariant<'a, String>, range: blaze_surface::Range| {
        verdict.diagnostics.push(BodyDiagnostic { code, text, start: range.start, end: range.end, notes: Covariant::new(Vec::new(), alloc) });
    };
    if let Some((_, range)) = diags().filter(|(kind, _)| *kind == K::Syntax).min_by_key(|(_, range)| (range.start, range.end)) {
        push(verdict, SYNTAX_CODE, Covariant::new(String::from_str("this body's text does not parse here"), alloc), range);
        return;
    }
    for finding in findings {
        if let BodyFinding::PointerRow { error, range } = finding {
            let text = format_covariant(alloc, format_args!("malformed function pointer effect row: {error}"));
            push(verdict, EFFECT_CODE, text, *range);
        }
    }
    for (kind, range) in diags() {
        let mut text = Covariant::new(String::new(), alloc);
        // rustc's code and words for each (the Reference's rule where rustc has no code).
        let code = match kind {
            K::Syntax => SYNTAX_CODE,
            K::CapabilityInEffectRow => {
                text.push_str(CAPABILITY_IN_ROW);
                EFFECT_CODE
            }
            K::BreakOutsideLoop => {
                text.push_str("`break` or `continue` outside of a loop");
                "E0268"
            }
            K::UndeclaredLabel => {
                text.push_str("use of undeclared label");
                "E0426"
            }
            K::ContinueToBlock => {
                text.push_str("`continue` pointing to a labeled block");
                "E0696"
            }
            K::AwaitOutsideAsync => {
                text.push_str("`await` is only allowed inside `async` functions and blocks");
                "E0728"
            }
            K::YieldOutsideCoroutine => {
                text.push_str("yield expression outside of coroutine literal");
                "E0627"
            }
            K::InclusiveRangeNoEnd => {
                text.push_str("inclusive range with no end");
                "E0586"
            }
            K::FormatArgMissing => {
                text.push_str("invalid reference to positional argument in format string");
                ""
            }
            K::FruInDestructuringAssignment => {
                text.push_str("functional record updates are not allowed in destructuring assignments");
                ""
            }
            K::PatternShadows => {
                text.push_str("this identifier pattern may not bind its name: it names a static, a tuple struct or a tuple variant (or is a `ref`, `mut` or `@` binding of a constant, a unit struct or a unit variant)");
                "E0530"
            }
            K::Asm(rule) => {
                text = format_covariant(alloc, format_args!("this `asm!` breaks the Reference's inline-assembly rule {rule:?}"));
                ""
            }
            K::UnstableCfgVersion => {
                text.push_str("`cfg(version)` is experimental and subject to change");
                "E0658"
            }
        };
        push(verdict, code, text, range);
    }
    verdict.diagnostics.sort_by_key(|d| (d.start, d.end, d.code));
}

/// Diagnostic code emitted for `blaze-effects` contract violations and malformed effect marks.
pub const EFFECT_CODE: &str = "effect";
const CAPABILITY_IN_ROW: &str = "runtime capabilities `alloc`, `fs` and `net` belong in a `using (...)` clause. Reserve `/ {..}` for intrinsic effects";

/// Maximum dependency-materialization rounds in [`run_effect_check_inner`] (rule 18: bounded progress).
const MAX_EFFECT_ROUNDS: usize = 16384;

/// Maximum ADT nesting depth inspected when classifying whether a `static` holds `UnsafeCell`.
const MAX_STATIC_CELL_DEPTH: usize = 16;

/// Maximum type nesting depth permitted in specialized `EffectInst` type arguments (rule 18).
const MAX_INST_TY_DEPTH: usize = 8;

/// Maximum distinct type-argument specializations per callee item within one root effect check
/// (rule 18: bounds polymorphic recursion).
const MAX_INSTS_PER_ITEM: usize = 64;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct ResolvedCallKey {
    caller: super::effects_driver::EffectInst,
    callee: blaze_typeck::ItemKey,
    args: blaze_typeck::List,
    is_method: bool,
}

#[derive(Clone, Copy, Debug)]
struct ResolvedCallEntry {
    item: blaze_typeck::ItemKey,
    args: Option<blaze_typeck::List>,
    is_allocator: bool,
    /// `true` when `callee` was a trait method and concrete impl selection succeeded (or fell
    /// back to a trait default method that has a body); `false` when still unresolved generic.
    resolved_method: bool,
    /// `true` for provably pure `core::ops::try_trait::{Try::branch, FromResidual::from_residual}`
    /// on `Option` or identity-error `Result<_, E>`.
    pure_override: bool,
}

/// Sysroot identities for the effect walk, computed once per root.
#[derive(Clone, Copy)]
struct EffectCrates {
    core: Option<[u8; 8]>,
    alloc: Option<[u8; 8]>,
    std: Option<[u8; 8]>,
}

impl EffectCrates {
    fn of<'n, S: NamesSource<'n>>(r: &Records<'_, 'n, S>) -> Self {
        if let Some(names) = r.names.solved() {
            let sysroot = names.graph().sysroot();
            let prefix = |id: blaze_scope::graph::CrateId| {
                names.crates().get(id.index()).map(|krate| krate.key.prefix())
            };
            return Self {
                core: sysroot.core.and_then(prefix),
                alloc: sysroot.alloc.and_then(prefix),
                std: sysroot.std.and_then(prefix),
            };
        }
        // Records lack graph slots. A program can supply lang items of its own,
        // so require the indexed lang item at its library definition site.
        let prefix = |lang: &str, module: &str, name: &str| {
            let lib = r.index.lang(lang)?;
            let home = r.names.home_of(lib)?;
            (r.names.name_of(lib)? == name && r.names.module_path(home)? == module)
                .then_some(lib.crate_prefix())
        };
        Self {
            core: prefix("unsafe_cell", "core::cell", "UnsafeCell"),
            alloc: prefix("owned_box", "alloc::boxed", "Box"),
            std: prefix("termination", "std::process", "Termination"),
        }
    }

    fn contains(self, lib: LibKey) -> bool {
        let prefix = Some(lib.crate_prefix());
        prefix == self.core || prefix == self.alloc || prefix == self.std
    }

    fn allocator_shim(self, lib: LibKey, name: &str) -> Option<(CapSet, EffectSet)> {
        if !self.contains(lib) {
            return None;
        }
        match name {
            "__rust_alloc" | "__rust_alloc_zeroed" | "__rust_realloc" | "__rust_dealloc" => {
                Some((CapSet::ALLOC, EffectSet::PURE))
            }
            "__rust_alloc_error_handler" => Some((CapSet::NONE, EffectSet::PANIC)),
            "__rust_no_alloc_shim_is_unstable_v2" => Some((CapSet::NONE, EffectSet::PURE)),
            _ => None,
        }
    }
}

struct ProjectEffectProvider<'p, 'r, 'n, S: NamesSource<'n>> {
    r: &'p Records<'r, 'n, S>,
    crates: EffectCrates,
    unsafe_cell: Option<blaze_typeck::ItemKey>,
    owned_box: Option<blaze_typeck::ItemKey>,
    non_null: Option<blaze_typeck::ItemKey>,
    maybe_uninit: Option<blaze_typeck::ItemKey>,
    manually_drop: Option<blaze_typeck::ItemKey>,
    fn_trait_methods: [Option<blaze_typeck::ItemKey>; 3],
    failed_heads: &'p Set<blaze_typeck::ItemKey>,
    failed_adts: &'p Set<blaze_typeck::ItemKey>,
    failed_statics: &'p Set<blaze_typeck::ItemKey>,
    failed_bodies: &'p Map<EffectInst, EffectBodyRefusal>,
    const_scalars: &'p Map<blaze_typeck::ItemKey, Option<u128>>,
    resolved_calls: &'p Map<ResolvedCallKey, ResolvedCallEntry>,
    resolved_store_calls: &'p Map<(blaze_typeck::ItemKey, blaze_typeck::List), ResolvedCallEntry>,
}

impl<'n, S: NamesSource<'n>> ProjectEffectProvider<'_, '_, 'n, S> {
    /// Only the solved graph certifies sysroot identity. A no-core crate can
    /// supply its own lang items without implementing core's progress laws.
    fn sysroot_lang(&self, item: blaze_typeck::LangItem) -> Option<LibKey> {
        let core = self.r.names.solved()?.graph().sysroot().core?;
        let key = self.r.index.lang(super::langs::lang_name(item)?)?;
        (self.r.names.crate_of(key)? == core.index()).then_some(key)
    }

    fn allocator_contract(&self, key: blaze_typeck::ItemKey) -> Option<(CapSet, EffectSet)> {
        if blaze_build::synthetic_item::is_synthetic_item_key(key) {
            return None;
        }
        // Methods (including erased Alloc handles) use their actual impl contracts.
        let lib = self.r.keys.library_in(self.r.names, key)?;
        let name = self.r.names.name_of(lib)?;
        if !matches!(name, "alloc" | "alloc_zeroed" | "realloc" | "dealloc" | "handle_alloc_error") {
            return self.crates.allocator_shim(lib, name);
        }
        if self.crates.alloc != Some(lib.crate_prefix()) {
            return None;
        }
        let shown = super::item_shown::ItemShown::of(self.r.names, self.r.keys, key);
        match shown.path()? {
            "alloc::alloc::alloc" | "alloc::alloc::alloc_zeroed" | "alloc::alloc::realloc"
            | "alloc::alloc::dealloc" => Some((CapSet::ALLOC, EffectSet::PURE)),
            "alloc::alloc::handle_alloc_error" => Some((CapSet::NONE, EffectSet::PANIC)),
            _ => None,
        }
    }

    fn is_in_core(&self, lib: LibKey) -> bool {
        self.crates.core == Some(lib.crate_prefix())
    }

    fn is_in_core_item(&self, key: blaze_typeck::ItemKey, lib: LibKey) -> bool {
        self.is_in_core(lib)
            || self.r.store.locals.head(key).is_some_and(|local| self.is_in_core(local.module))
    }

    fn item_written_name(&self, key: blaze_typeck::ItemKey, lib: LibKey) -> Option<&str> {
        if let Some(row) = self.r.store.locals.head(key).and_then(|local| {
            let enclosing = self.r.store.locals.body(local.enclosing)?;
            enclosing.rows.iter().find(|row| row.key == local.lib)
        }) {
            return Some(&row.name);
        }
        super::consts::written_name(self.r.names, lib)
    }

    fn is_in_core_or_alloc(&self, lib: LibKey) -> bool {
        let p = Some(lib.crate_prefix());
        p == self.crates.core || p == self.crates.alloc
    }

    fn is_panic_lang_item(&self, lib: LibKey) -> bool {
        self.r.index.lang_name_of(lib).is_some_and(|n| {
            super::consts::is_panic_lang(n)
                || matches!(
                    n,
                    "panic_impl"
                        | "panic_cannot_unwind"
                        | "panic_in_cleanup"
                        | "panic_null_pointer_dereference"
                        | "panic_invalid_enum_construction"
                        | "panic_nounwind_fmt"
                )
        })
    }

    /// Debug-only UB contract guards in `core`/`alloc` (`assert_unsafe_precondition!` -> local
    /// `const fn precondition_check`, `core::ub_checks::*`, `IndexRange::next_unchecked`), pure
    /// zero-provenance / static-str constructors (`ptr::without_provenance*`,
    /// `NonNull::without_provenance`, `fmt::Arguments::from_str`), and pure CPU pause/barrier
    /// hints (`core::hint::spin_loop`, `arm_shared::barrier::__isb`).
    fn is_ub_check_or_pure_core_fn(&self, key: blaze_typeck::ItemKey, lib: LibKey) -> bool {
        if self.r.store.locals.head(key).is_some_and(|local| {
            self.is_in_core_or_alloc(local.module) && self.r.store.locals.body(local.enclosing).is_some_and(|enclosing| {
                enclosing.rows.iter().any(|row| row.key == local.lib && row.name == "precondition_check")
            })
        }) {
            return true;
        }
        if self.is_in_core_or_alloc(lib)
            && super::consts::written_name(self.r.names, lib) == Some("precondition_check")
        {
            return true;
        }
        if !self.is_in_core(lib) {
            return false;
        }
        let shown = super::item_shown::ItemShown::of(self.r.names, self.r.keys, key);
        shown.path().is_some_and(|p| {
            p.starts_with("core::ub_checks::")
                || p == "core::hint::spin_loop"
                || p.starts_with("core::core_arch::arm_shared::barrier::")
                || p == "core::ops::index_range::<impl IndexRange>::next_unchecked"
                || p == "core::ops::index_range::<impl IndexRange>::next_back_unchecked"
                || p == "core::ptr::without_provenance"
                || p == "core::ptr::without_provenance_mut"
                || (p.starts_with("core::ptr::non_null::") && p.ends_with("::without_provenance"))
                || (p.starts_with("core::fmt::") && p.contains("Arguments") && p.ends_with("::from_str"))
                || (p.starts_with("core::sync::atomic::") && p.ends_with("::as_ptr"))
        })
    }

    /// Any `core::panicking::*` / `expect_failed` / `slice_*_fail` panic entry point whose runtime
    /// effect is strictly `EffectSet::PANIC` (never `Unseen::Foreign`).
    fn is_core_panic_fn(&self, key: blaze_typeck::ItemKey, lib: LibKey) -> bool {
        if self.is_panic_lang_item(lib) {
            return true;
        }
        if !self.is_in_core(lib) {
            return false;
        }
        if super::consts::written_name(self.r.names, lib) == Some("panic_impl") {
            return true;
        }
        let shown = super::item_shown::ItemShown::of(self.r.names, self.r.keys, key);
        shown.path().is_some_and(|p| {
            p.starts_with("core::panicking::")
                || matches!(
                    p,
                    "core::option::expect_failed"
                        | "core::option::unwrap_failed"
                        | "core::result::unwrap_failed"
                )
                || (p.starts_with("core::slice::index::slice_") && p.ends_with("_fail"))
                || p.starts_with("core::str::slice_error_fail")
        })
    }

    /// Whether `key` is one of `core::sync::atomic`'s low-level ordering-dispatch helpers
    /// (`atomic_load`, `atomic_store`, `atomic_compare_exchange`, etc.), whose only panic arm is
    /// an invalid `Ordering` enum discriminant and whose runtime effect is `EffectSet::STATE`.
    fn is_core_atomic_dispatch(&self, key: blaze_typeck::ItemKey, lib: LibKey) -> bool {
        if !self.is_in_core(lib) {
            return false;
        }
        let Some(name) = super::consts::written_name(self.r.names, lib) else {
            return false;
        };
        if !matches!(
            name,
            "atomic_load"
                | "atomic_store"
                | "atomic_compare_exchange"
                | "atomic_compare_exchange_weak"
                | "atomic_swap"
                | "atomic_add"
                | "atomic_sub"
                | "atomic_and"
                | "atomic_nand"
                | "atomic_or"
                | "atomic_xor"
                | "atomic_max"
                | "atomic_min"
                | "atomic_umax"
                | "atomic_umin"
                | "fence"
                | "compiler_fence"
        ) {
            return false;
        }
        let shown = super::item_shown::ItemShown::of(self.r.names, self.r.keys, key);
        shown.path().is_some_and(|p| p.starts_with("core::sync::atomic::"))
    }

    fn resolve_target_item(
        &self,
        key: blaze_typeck::ItemKey,
        args: Option<blaze_typeck::List>,
        is_method: bool,
        is_intrinsic: bool,
        is_allocator: bool,
    ) -> Result<blaze_effects::Answer<blaze_effects::Target<super::effects_driver::EffectInst>, super::effects_driver::EffectNeed>, super::effects_driver::EffectDriverError> {
        use blaze_effects::facts::{RowFrom, Target, Unseen};
        use blaze_effects::{Answer, Declared, ItemRow};
        use super::effects_driver::{EffectInst, EffectNeed};
        if self.r.store.ctors.contains_key(&key) {
            return Ok(Answer::Have(Target::Row { row: EffectSet::PURE, from: RowFrom::Trusted }));
        }
        if let Some((caps, intrinsic)) = self.allocator_contract(key) {
            // Target::Row still transports capabilities for legacy noalloc checks.
            let row = EffectCapBridge::legacy_effects_from_caps(caps).union(intrinsic);
            return Ok(Answer::Have(Target::Row { row, from: RowFrom::Foreign }));
        }
        let Some(head) = self.r.store.fns.get(&key) else {
            if self.failed_heads.contains(&key) {
                return Ok(Answer::Have(Target::Unseen(Unseen::NoBody)));
            }
            return Ok(Answer::Need(EffectNeed::Head(key)));
        };
        if self.is_ub_check_or_pure_core_fn(key, head.lib) {
            return Ok(Answer::Have(Target::Row { row: EffectSet::PURE, from: RowFrom::Intrinsic }));
        }
        // The lang item's uninit constructor initializes the unit field of a union.
        // Its construction has no effects, including when T has a destructor.
        if matches!(self.r.keys.origin(key), Some(super::keys::Origin::Member { kind: MemberKind::Fn, name, .. }) if name.as_ref() == "uninit") {
            if let Some(adt) = self.maybe_uninit {
                if let Some(imp) = head.container.and_then(|parent| self.r.store.impls.get(&parent)) {
                    if imp.trait_.is_none() && matches!(self.r.store.tys.view().node(imp.self_ty), Ok(PNode::Adt(item, _)) if item == adt) {
                        return Ok(Answer::Have(Target::Row { row: EffectSet::PURE, from: RowFrom::Trusted }));
                    }
                }
            }
        }
        if self.is_core_panic_fn(key, head.lib) {
            return Ok(Answer::Have(Target::Row { row: EffectSet::PANIC, from: RowFrom::Intrinsic }));
        }
        if self.is_core_atomic_dispatch(key, head.lib) {
            return Ok(Answer::Have(Target::Row { row: EffectSet::STATE, from: RowFrom::Intrinsic }));
        }
        let is_intrinsic = is_intrinsic || (head.qualifiers.typing().0 & blaze_typeck::TypeAttrs::INTRINSIC != 0);
        if is_intrinsic || !head.has_body {
            match head.authority.effects() {
                ItemRow::Declared(Declared::Bound(row) | Declared::Exact(row))
                | ItemRow::Trusted { bound: row, .. } => {
                    let from = if is_intrinsic { RowFrom::Intrinsic } else { RowFrom::Trusted };
                    return Ok(Answer::Have(Target::Row { row, from }));
                }
                ItemRow::Unmarked | ItemRow::Malformed(_) => {}
            }
        }
        if is_intrinsic {
            // The intrinsic table also lists the no-alloc shim. Preserve the same origin
            // requirement even when the call was classified as an intrinsic upstream.
            if self.crates.contains(head.lib) {
                if let Some(row) = self.item_written_name(key, head.lib).and_then(blaze_effects::intrinsic_effect_row) {
                    return Ok(Answer::Have(Target::Row { row, from: RowFrom::Intrinsic }));
                }
            }
            if !head.has_body {
                return Ok(Answer::Have(Target::Unseen(Unseen::Foreign)));
            }
        }
        if !head.has_body {
            use blaze_typeck::Abi;
            if is_allocator {
                let row = EffectCapBridge::legacy_effects_from_caps(CapSet::ALLOC);
                return Ok(Answer::Have(Target::Row { row, from: RowFrom::Bound }));
            }
            if is_method {
                return Ok(Answer::Have(Target::Unseen(Unseen::Generic)));
            }
            let name = self.item_written_name(key, head.lib);
            if head.header.abi == Abi::LlvmIntrinsic || self.is_in_core_item(key, head.lib) {
                if let Some(row) = name.and_then(blaze_effects::core_arch_intrinsic_effect_row) {
                    return Ok(Answer::Have(Target::Row { row, from: RowFrom::Intrinsic }));
                }
            }
            if matches!(head.header.abi, Abi::C | Abi::CUnwind | Abi::System | Abi::SystemUnwind) {
                if let Some(row) = name.and_then(blaze_effects::foreign_effect_row) {
                    return Ok(Answer::Have(Target::Row { row, from: RowFrom::Foreign }));
                }
            }
            return Ok(Answer::Have(Target::Unseen(Unseen::Foreign)));
        }
        let inst = EffectInst::item_with_args(key, args);
        if is_allocator {
            Ok(Answer::Have(Target::Allocator(inst)))
        } else {
            Ok(Answer::Have(Target::Body(inst)))
        }
    }

    fn ty_has_unsafe_cell(&self, ty: blaze_typeck::PTy) -> bool {
        ty_has_unsafe_cell_in(
            self.r.store.tys.view(),
            self.unsafe_cell,
            &|adt, check| self.r.store.adts.get(&adt).map(|row| row.fields.iter().any(|f| check(f.ty))),
            ty,
            &StaticSubstEnv::Empty,
            0,
        )
    }
}

/// Stack-linked generic argument frames for [`ty_has_unsafe_cell_in`], preserving enclosing
/// bindings across arbitrarily nested generic ADTs (e.g. `Outer<AtomicUsize>` -> `Inner<T>`)
/// with zero heap allocation.
#[derive(Clone, Copy)]
enum StaticSubstEnv<'a> {
    Empty,
    Frame {
        args: &'a [blaze_typeck::PTy],
        parent: &'a StaticSubstEnv<'a>,
    },
}

fn ty_has_unsafe_cell_in<'a, F>(
    tys: blaze_typeck::PTys<'a>,
    unsafe_cell: Option<blaze_typeck::ItemKey>,
    adt_fields: &F,
    ty: blaze_typeck::PTy,
    env: &StaticSubstEnv<'a>,
    depth: usize,
) -> bool
where
    F: Fn(blaze_typeck::ItemKey, &mut dyn FnMut(blaze_typeck::PTy) -> bool) -> Option<bool>,
{
    if depth >= MAX_STATIC_CELL_DEPTH {
        return true;
    }
    let Some(node) = tys.get(ty).copied() else {
        return true;
    };
    match node {
        blaze_typeck::PNode::Ref(..)
        | blaze_typeck::PNode::OutRef(_)
        | blaze_typeck::PNode::Ptr(..)
        | blaze_typeck::PNode::FnPtr(..)
        | blaze_typeck::PNode::FnDef(..)
        | blaze_typeck::PNode::Bool
        | blaze_typeck::PNode::Char
        | blaze_typeck::PNode::Int(_)
        | blaze_typeck::PNode::Uint(_)
        | blaze_typeck::PNode::Float(_)
        | blaze_typeck::PNode::Str
        | blaze_typeck::PNode::Never
        | blaze_typeck::PNode::ConstValue { .. }
        | blaze_typeck::PNode::ConstParam(_)
        | blaze_typeck::PNode::Foreign(_) => false,
        blaze_typeck::PNode::Param(ix) => match env {
            StaticSubstEnv::Frame { args, parent } => match usize::try_from(ix).ok().and_then(|i| args.get(i)) {
                // Popping a substitution frame resolves an already-entered generic argument in its
                // enclosing scope; `parent` depth is bounded by `MAX_STATIC_CELL_DEPTH` ADT pushes,
                // so resolving `Param` does not burn extra structural depth.
                Some(&arg) => ty_has_unsafe_cell_in(tys, unsafe_cell, adt_fields, arg, parent, depth),
                None => true,
            },
            StaticSubstEnv::Empty => true,
        },
        blaze_typeck::PNode::Pat(inner, _)
        | blaze_typeck::PNode::Array(inner, _)
        | blaze_typeck::PNode::Slice(inner) => {
            ty_has_unsafe_cell_in(tys, unsafe_cell, adt_fields, inner, env, depth + 1)
        }
        blaze_typeck::PNode::Tuple(list)
        | blaze_typeck::PNode::Record(_, list)
        | blaze_typeck::PNode::Union(list) => tys.list(list).map_or(true, |elems| {
            elems.iter().any(|&e| ty_has_unsafe_cell_in(tys, unsafe_cell, adt_fields, e, env, depth + 1))
        }),
        blaze_typeck::PNode::Adt(adt, list) => {
            if Some(adt) == unsafe_cell {
                return true;
            }
            let Ok(adt_args) = tys.list(list) else {
                return true;
            };
            let child_env = StaticSubstEnv::Frame { args: adt_args, parent: env };
            if let Some(found) = adt_fields(adt, &mut |field_ty| {
                ty_has_unsafe_cell_in(tys, unsafe_cell, adt_fields, field_ty, &child_env, depth + 1)
            }) {
                found
            } else {
                adt_args.iter().any(|&a| ty_has_unsafe_cell_in(tys, unsafe_cell, adt_fields, a, env, depth + 1))
            }
        }
        blaze_typeck::PNode::Opaque(..)
        | blaze_typeck::PNode::Alias { .. }
        | blaze_typeck::PNode::Closure { .. }
        | blaze_typeck::PNode::Coroutine { .. }
        | blaze_typeck::PNode::Future(..)
        | blaze_typeck::PNode::Dynamic(_)
        | blaze_typeck::PNode::ExTrait(..)
        | blaze_typeck::PNode::ExAuto(_)
        | blaze_typeck::PNode::ExProj { .. }
        | blaze_typeck::PNode::Infer
        | blaze_typeck::PNode::Error => true,
    }
}

impl<'n, S: NamesSource<'n>> super::effects_driver::EffectProvider for ProjectEffectProvider<'_, '_, 'n, S> {
    fn is_range_adt(&self, adt: Ck) -> bool {
        self.sysroot_lang(blaze_typeck::LangItem::Range).map(checker_of) == Some(adt)
    }

    fn is_range_next(&self, caller: EffectInst, callee: Ck, args: blaze_typeck::List) -> bool {
        use blaze_typeck::LangItem;
        let Some(entry) = self.resolved_calls.get(&ResolvedCallKey { caller, callee, args, is_method: true }) else {
            return false;
        };
        // Shape-only selection carries no concrete arguments. Require the
        // actual sysroot impl specialized to one primitive Step type.
        let (true, Some(selected)) = (entry.resolved_method, entry.args) else { return false };
        let tys = self.r.store.tys.view();
        let Ok(&[step]) = tys.list(selected) else { return false };
        if !matches!(tys.get(step), Some(PNode::Int(_) | PNode::Uint(_) | PNode::Char)) {
            return false;
        }
        let Some((trait_key, name)) = effect_trait_member(self.r, callee) else { return false };
        let Some(owner) = self.r.keys.library_in(self.r.names, trait_key) else { return false };
        let Some(next) = self.sysroot_lang(LangItem::IteratorNext) else { return false };
        let mut exact = false;
        if !self.r.names.each_member(owner, &mut |member| {
            exact |= member.key == next && member.name == Some(name);
        }) || !exact {
            return false;
        }
        let Some(impl_key) = self.r.store.fns.get(&entry.item).and_then(|head| head.container) else {
            return false;
        };
        let Some(imp) = self.r.store.impls.get(&impl_key) else { return false };
        if imp.trait_ != Some(trait_key)
            || !self.r.keys.library_in(self.r.names, impl_key).is_some_and(|lib| self.is_in_core(lib))
            || !matches!(tys.get(imp.self_ty), Some(PNode::Adt(key, _)) if self.is_range_adt(*key))
        {
            return false;
        }
        // The AIR scanner follows 0 out of the loop and 1 into the body.
        let (Some(none), Some(some)) = (self.sysroot_lang(LangItem::OptionNone), self.sysroot_lang(LangItem::OptionSome))
        else { return false };
        let Some(ctor) = self.r.store.ctors.get(&checker_of(some)) else { return false };
        let Some(option) = self.r.store.adts.get(&ctor.adt) else { return false };
        let [empty, full] = option.variants.as_slice() else { return false };
        empty.key == checker_of(none) && full.key == checker_of(some) && option.discrs.as_slice() == [0, 1]
    }

    fn drop_with_method(&self) -> Option<Ck> {
        let tr = super::langs::find(
            self.r.index,
            crate::resolve::Paths { names: self.r.names },
            blaze_typeck::LangItem::DropWith,
        ).ok().flatten()?;
        self.r.keys.filed_member(checker_of(tr), MemberKind::Fn, "drop_with")
    }

    fn fn_summary(
        &self,
        key: blaze_typeck::ItemKey,
    ) -> Result<blaze_effects::Answer<Option<super::effects_driver::FnEffectSummary<'_>>, super::effects_driver::EffectNeed>, super::effects_driver::EffectDriverError> {
        use blaze_effects::Answer;
        use super::effects_driver::{EffectNeed, FnEffectSummary};
        if let Some(head) = self.r.store.fns.get(&key) {
            return Ok(Answer::Have(Some(FnEffectSummary {
                declared: head.authority.effects(),
                param_effects: &head.effect_type_params,
                pointer_bounds: &head.fn_ptr_effects,
                inputs: &head.inputs,
                input_tys: self.r.store.tys.view(),
            })));
        }
        if self.r.store.ctors.contains_key(&key) || self.failed_heads.contains(&key) {
            return Ok(Answer::Have(None));
        }
        Ok(Answer::Need(EffectNeed::Head(key)))
    }

    fn static_kind(
        &self,
        key: blaze_typeck::ItemKey,
    ) -> Result<blaze_effects::Answer<blaze_effects::StaticKind, super::effects_driver::EffectNeed>, super::effects_driver::EffectDriverError> {
        use blaze_effects::{Answer, StaticKind};
        use super::effects_driver::EffectNeed;
        if let Some(&mutbl) = self.r.store.statics.get(&key) {
            if mutbl == blaze_typeck::Mutbl::Mut {
                return Ok(Answer::Have(StaticKind::Mutable));
            }
            let interior = self
                .r
                .store
                .fns
                .get(&key)
                .is_some_and(|head| self.ty_has_unsafe_cell(head.output));
            return Ok(Answer::Have(if interior { StaticKind::Interior } else { StaticKind::Frozen }));
        }
        if self.failed_statics.contains(&key) {
            return Ok(Answer::Have(StaticKind::Mutable));
        }
        Ok(Answer::Need(EffectNeed::Static(key)))
    }

    fn resolve_callee(
        &self,
        callee: EffectCallee,
    ) -> Result<blaze_effects::Answer<blaze_effects::Target<super::effects_driver::EffectInst>, super::effects_driver::EffectNeed>, super::effects_driver::EffectDriverError> {
        let (key, is_method, is_intrinsic) = match callee {
            EffectCallee::FnItem { key, .. } => (key, false, false),
            EffectCallee::Method { key, .. } => (key, true, false),
            EffectCallee::Intrinsic { key, .. } => (key, false, true),
        };
        self.resolve_target_item(key, None, is_method, is_intrinsic, false)
    }

    fn resolve_call_in(
        &self,
        caller: super::effects_driver::EffectInst,
        callee: EffectCallee,
    ) -> Result<blaze_effects::Answer<blaze_effects::Target<super::effects_driver::EffectInst>, super::effects_driver::EffectNeed>, super::effects_driver::EffectDriverError> {
        use blaze_effects::Answer;
        use super::effects_driver::EffectNeed;
        match callee {
            EffectCallee::Intrinsic { key, .. } => self.resolve_target_item(key, None, false, true, false),
            EffectCallee::FnItem { key, args } if args.len == 0 => {
                self.resolve_target_item(key, None, false, false, false)
            }
            EffectCallee::FnItem { key, args } | EffectCallee::Method { key, args } => {
                let is_method = matches!(callee, EffectCallee::Method { .. });
                let rkey = ResolvedCallKey { caller, callee: key, args, is_method };
                if let Some(&entry) = self.resolved_calls.get(&rkey) {
                    if entry.pure_override {
                        return Ok(Answer::Have(blaze_effects::Target::Row {
                            row: blaze_effects::EffectSet::PURE,
                            from: blaze_effects::facts::RowFrom::Trusted,
                        }));
                    }
                    return self.resolve_target_item(
                        entry.item,
                        entry.args,
                        is_method && !entry.resolved_method,
                        false,
                        entry.is_allocator,
                    );
                }
                Ok(Answer::Need(EffectNeed::ResolveCall { caller, callee: key, args, is_method }))
            }
        }
    }

    fn resolve_store_fn_def(
        &self,
        key: blaze_typeck::ItemKey,
        args: blaze_typeck::List,
    ) -> Result<blaze_effects::Answer<blaze_effects::Target<super::effects_driver::EffectInst>, super::effects_driver::EffectNeed>, super::effects_driver::EffectDriverError> {
        use blaze_effects::Answer;
        use super::effects_driver::EffectNeed;
        if let Some(&entry) = self.resolved_store_calls.get(&(key, args)) {
            if entry.pure_override {
                return Ok(Answer::Have(blaze_effects::Target::Row {
                    row: blaze_effects::EffectSet::PURE,
                    from: blaze_effects::facts::RowFrom::Trusted,
                }));
            }
            return self.resolve_target_item(
                entry.item,
                entry.args,
                !entry.resolved_method,
                false,
                entry.is_allocator,
            );
        }
        Ok(Answer::Need(EffectNeed::ResolveStoreCall { callee: key, args }))
    }

    fn store_tys(&self) -> blaze_typeck::PTys<'_> {
        self.r.store.tys.view()
    }

    fn is_box_adt(&self, adt: blaze_typeck::ItemKey) -> bool {
        self.owned_box == Some(adt)
    }

    fn is_non_null_adt(&self, adt: blaze_typeck::ItemKey) -> bool {
        self.non_null == Some(adt)
    }

    fn is_unsafe_cell_adt(&self, adt: blaze_typeck::ItemKey) -> bool {
        self.unsafe_cell == Some(adt)
    }

    fn is_nonzero_adt(&self, adt: blaze_typeck::ItemKey) -> bool {
        let Some(lib) = self.r.keys.library_in(self.r.names, adt) else {
            return false;
        };
        if !self.is_in_core(lib) || self.r.names.name_of(lib) != Some("NonZero") {
            return false;
        }
        super::item_shown::ItemShown::of(self.r.names, self.r.keys, adt).path()
            == Some("core::num::nonzero::NonZero")
    }

    fn is_atomic_adt(&self, adt: blaze_typeck::ItemKey) -> bool {
        let Some(lib) = self.r.keys.library_in(self.r.names, adt) else {
            return false;
        };
        if !self.is_in_core(lib) || self.r.names.name_of(lib) != Some("Atomic") {
            return false;
        }
        super::item_shown::ItemShown::of(self.r.names, self.r.keys, adt).path()
            == Some("core::sync::atomic::Atomic")
    }

    fn is_maybe_uninit_adt(&self, adt: blaze_typeck::ItemKey) -> bool {
        self.maybe_uninit == Some(adt)
    }

    fn is_manually_drop_adt(&self, adt: blaze_typeck::ItemKey) -> bool {
        self.manually_drop == Some(adt)
    }

    fn const_item_scalar(
        &self,
        key: blaze_typeck::ItemKey,
    ) -> Result<blaze_effects::Answer<Option<u128>, super::effects_driver::EffectNeed>, super::effects_driver::EffectDriverError> {
        use blaze_effects::Answer;
        use super::effects_driver::EffectNeed;
        if let Some(&val) = self.const_scalars.get(&key) {
            return Ok(Answer::Have(val));
        }
        Ok(Answer::Need(EffectNeed::ConstItem(key)))
    }

    fn adt_fields(
        &self,
        adt: blaze_typeck::ItemKey,
    ) -> Result<blaze_effects::Answer<Option<&[blaze_typeck::Field]>, super::effects_driver::EffectNeed>, super::effects_driver::EffectDriverError> {
        use blaze_effects::Answer;
        use super::effects_driver::EffectNeed;
        if let Some(row) = self.r.store.adts.get(&adt) {
            return Ok(Answer::Have(Some(&row.fields)));
        }
        if self.failed_adts.contains(&adt) {
            return Ok(Answer::Have(None));
        }
        Ok(Answer::Need(EffectNeed::Adt(adt)))
    }

    fn is_fn_trait_method(&self, key: blaze_typeck::ItemKey) -> bool {
        self.fn_trait_methods.contains(&Some(key))
    }

    fn is_trait_method(&self, key: blaze_typeck::ItemKey) -> bool {
        self.is_fn_trait_method(key) || effect_trait_member(self.r, key).is_some()
    }

    fn is_transmute_intrinsic(&self, key: blaze_typeck::ItemKey) -> bool {
        let Some(head) = self.r.store.fns.get(&key) else {
            return false;
        };
        if head.qualifiers.typing().0 & blaze_typeck::TypeAttrs::INTRINSIC == 0 {
            return false;
        }
        matches!(super::consts::written_name(self.r.names, head.lib), Some("transmute" | "transmute_unchecked"))
    }

    fn is_const_eval_select_intrinsic(&self, key: blaze_typeck::ItemKey) -> bool {
        let Some(head) = self.r.store.fns.get(&key) else {
            return false;
        };
        if head.qualifiers.typing().0 & blaze_typeck::TypeAttrs::INTRINSIC == 0 {
            return false;
        }
        matches!(super::consts::written_name(self.r.names, head.lib), Some("const_eval_select"))
    }

    fn format_inst(&self, inst: super::effects_driver::EffectInst, out: &mut dyn core::fmt::Write) {
        match inst {
            super::effects_driver::EffectInst::Item { key: k, .. } => self.format_item(k, out),
            super::effects_driver::EffectInst::Closure { owner, ordinal, .. } => {
                self.format_item(owner, out);
                blaze_own::text::format_into(out, format_args!("::{{closure#{ordinal}}}"));
            }
        }
    }

    fn format_item(&self, key: blaze_typeck::ItemKey, out: &mut dyn core::fmt::Write) {
        let shown = super::item_shown::ItemShown::of(self.r.names, self.r.keys, key);
        match shown.path() {
            Some(path) => blaze_own::text::format_into(out, format_args!("{path}")),
            None => blaze_own::text::format_into(out, format_args!("{}", shown.boxed())),
        }
    }

    fn body_refusal(&self, inst: EffectInst) -> Option<&dyn core::fmt::Display> {
        self.failed_bodies.get(&inst.unspecialized()).map(|refusal| refusal as &dyn core::fmt::Display)
    }
}

struct ProjectEffectBodies<'b, 'n, 'a> {
    root_inst: super::effects_driver::EffectInst,
    closure_rows: &'b OrderMap<EffectInst, blaze_effects::ItemRow>,
    cached: &'b Map<super::effects_driver::EffectInst, EffectAir<'a>>,
    failed_bodies: &'b Map<EffectInst, EffectBodyRefusal>,
    store: &'b Store<'n>,
}

fn declared_unseen_row(effects: blaze_effects::ItemRow) -> blaze_effects::EffectSet {
    use blaze_effects::{Declared, ItemRow};
    match effects {
        ItemRow::Declared(Declared::Bound(bound) | Declared::Exact(bound))
        | ItemRow::Trusted { bound, .. } => bound,
        ItemRow::Unmarked | ItemRow::Malformed(_) => EffectSet::HOST_ALL,
    }
}

impl super::effects_driver::EffectBodies for ProjectEffectBodies<'_, '_, '_> {
    fn ask_body(
        &mut self,
        inst: super::effects_driver::EffectInst,
    ) -> Result<blaze_effects::Answer<super::effects_driver::BodyOrSummary<'_>, super::effects_driver::EffectNeed>, super::effects_driver::EffectDriverError> {
        use blaze_effects::{Answer, ItemRow};
        use super::effects_driver::{BodyOrSummary, EffectInst, EffectNeed, FnEffectSummary};
        let body_key = inst.unspecialized();
        if self.failed_bodies.contains_key(&body_key) {
            let row = match inst {
                EffectInst::Item { key, .. } => self
                    .store
                    .fns
                    .get(&key)
                    .map_or(blaze_effects::EffectSet::HOST_ALL, |head| declared_unseen_row(head.authority.effects())),
                EffectInst::Closure { .. } => blaze_effects::EffectSet::HOST_ALL,
            };
            let summary = blaze_effects::Summary::unseen(row, blaze_effects::Unseen::NoBody);
            return Ok(Answer::Have(BodyOrSummary::Summary(summary)));
        }
        let Some(entry) = self.cached.get(&body_key) else {
            return Ok(Answer::Need(EffectNeed::Body(body_key)));
        };
        let Ok(verified) = entry.view() else {
            return Ok(Answer::Need(EffectNeed::Body(body_key)));
        };
        if inst == self.root_inst {
            return Ok(Answer::Have(BodyOrSummary::RootBody(verified)));
        }
        let summary = match inst {
            EffectInst::Item { key, .. } => match self.store.fns.get(&key) {
                Some(head) => FnEffectSummary {
                    declared: head.authority.effects(),
                    param_effects: &head.effect_type_params,
                    pointer_bounds: &head.fn_ptr_effects,
                    inputs: &head.inputs,
                    input_tys: self.store.tys.view(),
                },
                None => FnEffectSummary::unmarked(&[], self.store.tys.view()),
            },
            EffectInst::Closure { owner, .. } => match self.store.fns.get(&owner) {
                Some(head) => FnEffectSummary {
                    declared: self.closure_rows.get(&body_key).copied().unwrap_or(ItemRow::Unmarked),
                    param_effects: &head.effect_type_params,
                    pointer_bounds: &[],
                    inputs: &[],
                    input_tys: self.store.tys.view(),
                },
                None => FnEffectSummary::unmarked(&[], self.store.tys.view()),
            },
        };
        Ok(Answer::Have(BodyOrSummary::Body { body: verified, summary }))
    }
}

fn parse_effect_float<'a>(text: &str, ty: blaze_typeck::PTy, tys: blaze_typeck::PTys<'_>, alloc: Alloc<'a>) -> Option<u128> {
    let raw = text.trim();
    let stripped = raw.strip_suffix("f32").or_else(|| raw.strip_suffix("f64")).unwrap_or(raw);
    let mut clean = guard(with alloc = alloc { String::with_capacity(stripped.len().min(128)) }, alloc);
    for c in stripped.chars() {
        if c != '_' {
            with alloc = alloc { clean.0.push(c); }
        }
    }
    let PNode::Float(float) = tys.get(ty).copied()? else { return None };
    match float {
        blaze_typeck::FloatTy::F32 => clean.0.parse::<f32>().ok().map(|v| u128::from(v.to_bits())),
        blaze_typeck::FloatTy::F64 => clean.0.parse::<f64>().ok().map(|v| u128::from(v.to_bits())),
        blaze_typeck::FloatTy::F16 | blaze_typeck::FloatTy::F128 => None,
    }
}

enum EffectLowerError {
    Binding(CheckFail),
    TypeTable(blaze_typeck::CheckError),
    Lower(blaze_build::BuildError),
    Frame(blaze_mem::MemError),
}

enum EffectBodyRefusal {
    Want(super::fill::FillError),
    Head(HeadError),
    Body(BodyError),
    Spell(Why),
    Check(CheckFail),
    Unavailable(&'static str),
    Lower(EffectLowerError),
}

impl core::fmt::Display for EffectBodyRefusal {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Want(error) => write!(f, "callee head lookup failed: {error}"),
            Self::Head(error) => write!(f, "callee head failed: {error}"),
            Self::Body(error) => write!(f, "lower_made failed: {error}"),
            Self::Spell(error) => write!(f, "spelling failed: {error:?}"),
            Self::Check(error) => write!(f, "callee check failed: {error}"),
            Self::Unavailable(why) => f.write_str(why),
            Self::Lower(EffectLowerError::Binding(error)) => write!(f, "effect argument binding failed: {error}"),
            Self::Lower(EffectLowerError::Lower(error)) => write!(f, "{error}"),
            Self::Lower(EffectLowerError::TypeTable(error)) => write!(f, "could not read the body type table: {error}"),
            Self::Lower(EffectLowerError::Frame(error)) => write!(f, "could not reserve effect scratch: {error:?}"),
        }
    }
}

impl From<blaze_build::BuildError> for EffectLowerError {
    fn from(error: blaze_build::BuildError) -> Self {
        Self::Lower(error)
    }
}

struct EffectLowerFacts<'a, 'r, 'n, S> {
    records: &'a Records<'r, 'n, S>,
    scope: &'a super::check::BodyScope<'a>,
    owner: Ck,
    closure_tys: blaze_typeck::PTys<'a>,
    closures: &'a [(blaze_build::FnTrait, PTy, PTy)],
    ints: &'a [(ExprId, u128)],
    floats: &'a [(ExprId, u128)],
    strings: &'a [(ExprId, &'a [u8])],
    int_pats: &'a [(PatId, u128)],
    float_pats: &'a [(PatId, u128)],
    string_pats: &'a [(PatId, &'a [u8])],
    deref: [Option<Ck>; 2],
    index: [Option<Ck>; 2],
    fn_traits: [Option<Ck>; 3],
    drop: Option<Ck>,
}

fn literal<K: Ord, V: Copy>(rows: &[(K, V)], key: K) -> Option<V> {
    let index = rows.binary_search_by(|row| row.0.cmp(&key)).ok()?;
    Some(rows.get(index)?.1)
}

impl<'n, S: NamesSource<'n>> blaze_build::layout::LayoutFacts for EffectLowerFacts<'_, '_, 'n, S> {
    fn adt(&self, key: Ck) -> Option<blaze_typeck::Adt<'_>> {
        let row = self.records.store.adts.get(&key)?;
        Some(blaze_typeck::Adt {
            kind: row.kind,
            generics: row.generics,
            variants: &row.variants,
            fields: &row.fields,
            types: self.records.store.tys.view(),
        })
    }

    fn repr(&self, key: Ck) -> Result<blaze_build::layout::ReprAttrs, blaze_build::layout::Missing> {
        self.records.store.adts.get(&key).map(|row| row.repr)
            .ok_or(blaze_build::layout::Missing { item: key })
    }

    fn discriminant(&self, key: Ck, variant: u32) -> Result<Option<i128>, blaze_build::layout::Missing> {
        let row = self.records.store.adts.get(&key).ok_or(blaze_build::layout::Missing { item: key })?;
        Ok(usize::try_from(variant).ok().and_then(|i| row.discrs.as_slice().get(i)).copied())
    }

    fn valid_range(&self, key: Ck) -> Result<blaze_build::layout::ValidRange, blaze_build::layout::Missing> {
        self.records.store.adts.get(&key).map(|row| row.valid)
            .ok_or(blaze_build::layout::Missing { item: key })
    }

    fn normalize(
        &self,
        trait_: Ck,
        name: blaze_typeck::Name,
        args: &[PTy],
        ground: &mut blaze_typeck::PortableTys<'_>,
    ) -> Result<blaze_build::NormStep, blaze_build::BuildError> {
        use blaze_build::{BuildError, NormStep};
        let world = super::check::world_at(self.records, self.scope);
        let alloc = ground.alloc();
        if let Some(norm) = blaze_typeck::normalize_projection(&world, trait_, name, args, ground, alloc)
            .map_err(BuildError::Select)?
        {
            return Ok(NormStep::Reduced(norm));
        }
        // Effect AIR describes a polymorphic body; ungrounded projections stay symbolic
        // `PNode::Alias` (`NormStep::Irreducible` halts `normalize_ground` in 1 step).
        let full = |_| BuildError::Malformed { what: "the effect AIR projection type table is full" };
        let args = ground.intern_list(args).map_err(full)?;
        ground.intern(PNode::Alias { trait_, name, args }).map(NormStep::Irreducible).map_err(full)
    }

    fn closure(&self, owner: Ck, ordinal: u32) -> Option<blaze_build::layout::ClosureFacts<'_>> {
        if owner != self.owner {
            return None;
        }
        let &(kind, sig, env) = self.closures.get(usize::try_from(ordinal).ok()?)?;
        Some(blaze_build::layout::ClosureFacts { types: self.closure_tys, kind, sig, env })
    }

    fn opaque_hidden(&self, opaque: Ck, args: &[PTy], ground: &mut blaze_typeck::PortableTys<'_>) -> Result<PTy, blaze_build::BuildError> {
        // Effect AIR describes a polymorphic body without revealing its opaque types.
        let full = |_| blaze_build::BuildError::Malformed { what: "the effect AIR opaque type table is full" };
        let args = ground.intern_list(args).map_err(full)?;
        ground.intern(PNode::Opaque(opaque, args)).map_err(full)
    }
}

impl<'n, S: NamesSource<'n>> blaze_build::Adts for EffectLowerFacts<'_, '_, 'n, S> {
    fn adt(&self, key: Ck) -> Option<blaze_typeck::Adt<'_>> {
        self.facts().adt(key)
    }

    fn facts(&self) -> &dyn blaze_build::layout::LayoutFacts { self }

    fn symbolic_air(&self) -> bool { true }

    fn overflow_checks(&self) -> blaze_build::OverflowChecks { blaze_build::OverflowChecks::On }

    fn ub_checks(&self) -> blaze_build::UbChecks { blaze_build::UbChecks::Off }

    fn static_item(&self, item: Ck) -> Option<blaze_build::StaticItem> {
        let mutable = *self.records.store.statics.get(&item)? == blaze_typeck::Mutbl::Mut;
        let (thread_local, extern_weak, single_threaded_wasm) =
            super::statics::static_attrs_of(self.records, item).ok()?;
        Some(blaze_build::StaticItem {
            thread_local: thread_local && !single_threaded_wasm,
            mutable,
            extern_weak,
        })
    }

    fn fn_sig_meta(&self, item: Ck) -> blaze_build::FnSigMeta<'_> {
        self.records
            .store
            .fns
            .get(&item)
            .map_or(blaze_build::FnSigMeta::default(), |head| head.sig_meta())
    }

    fn intrinsic(&self, item: Ck) -> Option<blaze_build::Intrinsic> {
        let head = self.records.store.fns.get(&item)?;
        if head.qualifiers.typing().0 & blaze_typeck::TypeAttrs::INTRINSIC == 0 {
            return None;
        }
        let name = super::consts::written_name(self.records.names, head.lib)?;
        blaze_build::intrinsics::Which::named(name).ok().map(blaze_build::Intrinsic::Table)
    }

    fn lang_adt(&self, item: blaze_typeck::LangItem) -> Option<Ck> {
        super::langs::find(self.records.index, crate::resolve::Paths { names: self.records.names }, item)
            .ok().flatten().map(checker_of)
    }

    fn int_lit(&self, _: Ck, expr: ExprId) -> Option<u128> { literal(self.ints, expr) }
    fn float_lit(&self, _: Ck, expr: ExprId) -> Option<u128> { literal(self.floats, expr) }
    fn str_lit(&self, _: Ck, expr: ExprId) -> Option<&str> {
        core::str::from_utf8(literal(self.strings, expr)?).ok()
    }
    fn byte_str(&self, _: Ck, expr: ExprId) -> Option<&[u8]> { literal(self.strings, expr) }
    fn int_pat(&self, _: Ck, pat: PatId) -> Option<u128> { literal(self.int_pats, pat) }
    fn float_pat(&self, _: Ck, pat: PatId) -> Option<u128> { literal(self.float_pats, pat) }
    fn str_pat(&self, _: Ck, pat: PatId) -> Option<&[u8]> { literal(self.string_pats, pat) }

    fn deref_fn(&self, mutbl: blaze_typeck::Mutbl) -> Option<Ck> {
        *self.deref.get(usize::from(mutbl == blaze_typeck::Mutbl::Mut))?
    }

    fn index_fn(&self, mutbl: blaze_typeck::Mutbl) -> Option<Ck> {
        *self.index.get(usize::from(mutbl == blaze_typeck::Mutbl::Mut))?
    }

    fn fn_trait_method(&self, which: blaze_build::FnTrait) -> Option<Ck> {
        *self.fn_traits.get(match which {
            blaze_build::FnTrait::Fn => 0,
            blaze_build::FnTrait::FnMut => 1,
            blaze_build::FnTrait::FnOnce => 2,
        })?
    }

    fn drop_impl(&self, ty: PTy, ground: &mut blaze_typeck::PortableTys<'_>) -> Result<Option<Ck>, blaze_build::BuildError> {
        use blaze_build::BuildError;
        let node = ground.view().node(ty).map_err(|_| BuildError::Malformed { what: "an effect AIR ground type" })?;
        let PNode::Adt(adt, _) = node else { return Ok(None) };
        let Some(trait_) = self.records.index.lang("drop").map(checker_of) else { return Ok(None) };
        let world = super::check::world_at(self.records, self.scope);
        match blaze_typeck::adt_drop_impl(&world, trait_, adt, ground.alloc()).map_err(BuildError::Select)? {
            Some(_) => self.drop.map(Some).ok_or(BuildError::NoLangFn { expr: None, name: "drop" }),
            None => Ok(None),
        }
    }
}

fn ensure_lang_trait_fn<'n, S: NamesSource<'n>>(
    r: &mut Records<'_, 'n, S>,
    trait_lang: &str,
    method: &str,
) -> Option<blaze_typeck::ItemKey> {
    let lib = r.index.lang(trait_lang)?;
    let trait_key = checker_of(lib);
    if let Some(k) = r.keys.filed_member(trait_key, MemberKind::Fn, method) {
        return Some(k);
    }
    r.store.ensure(r.names, r.keys, Want::Head(lib)).ok()?;
    r.store.ensure(r.names, r.keys, Want::Members(lib)).ok()?;
    r.keys.filed_member(trait_key, MemberKind::Fn, method)
}

/// The effect scanner receives only a type for an indirect call and an operand
/// index for a bound. Preserve the identity of frozen values in its private AIR.
/// No statement moves, so argument evaluation and unwind edges stay in source order.
fn project_effect_operands<'a>(
    air: &mut blaze_build::LoweredAir<Alloc<'a>>,
    ground: &mut blaze_typeck::PortableTys<'a>,
    bounds: &[(u32, EffectSet)],
    orders: &[(blaze_typeck::Range, Ck, crate::guarded::OwnedVec<'_, Option<usize>>)],
    scratch: Alloc<'_>,
    output: Alloc<'a>,
) -> Result<crate::guarded::OwnedVec<'a, (blaze_typeck::typed_body::AirTy, Callback)>, blaze_build::BuildError> {
    use blaze_typeck::typed_body::{AirBodyBuilder, AirTy, CastKind, ConstDecl, ConstId,
        ConstKind, LocalKind, Operand, PortableTy, PortableTys, StmtKind, Value};
    use blaze_own::{DropWith, LinearGuard};
    use crate::guarded::OwnedVec;
    use blaze_build::BuildError;
    let bad = || BuildError::Malformed { what: "effect AIR call operand" };
    let mut callbacks = OwnedVec::new_in(output);
    let view = air.body.verify().map_err(BuildError::AirBody)?.view();
    // All writes join regardless of block order. A reification stays exact
    // only while every definition names the same callable type.
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum Origin {
        Unset,
        Known(EffectSet),
        Reified(AirTy),
        Unknown,
    }
    impl Origin {
        fn join(&mut self, incoming: Self) -> bool {
            let next = match (*self, incoming) {
                (Self::Unset, x) | (x, Self::Unset) => x,
                (Self::Unknown, _) | (_, Self::Unknown) => Self::Unknown,
                (Self::Known(a), Self::Known(b)) => Self::Known(a.union(b)),
                (Self::Reified(a), Self::Reified(b)) if a == b => Self::Reified(a),
                (Self::Reified(_), Self::Reified(_) | Self::Known(_))
                | (Self::Known(_), Self::Reified(_)) => Self::Unknown,
            };
            let changed = next != *self;
            *self = next;
            changed
        }
    }
    let mut sources = OwnedVec::new_in(scratch);
    let pointer = |ty| matches!(view.tys.get(ty), Some(PortableTy::FnPtr { .. }));
    if view.locals.iter().any(|local| pointer(local.ty)) {
        use blaze_typeck::typed_body::{BorrowKind, PlaceId};
        let place_of = |id: PlaceId| view.places.get(id.index()).ok_or_else(bad);
        let mut copies = OwnedVec::new_in(scratch);
        sources.reserve_in(view.locals.len());
        for local in view.locals {
            // An unbounded parameter already contains an arbitrary value.
            let seed = if let LocalKind::Param(slot) = local.kind {
                match bounds.binary_search_by_key(&slot, |&(i, _)| i) {
                    Ok(i) => Origin::Known(bounds.get(i).ok_or_else(bad)?.1),
                    Err(_) => Origin::Unknown,
                }
            } else {
                Origin::Unset
            };
            sources.push_in(seed);
        }
        let states = sources.as_mut_slice();
        for &dest in view.asm_outputs.iter().flatten() {
            *states.get_mut(place_of(dest)?.local.index()).ok_or_else(bad)? = Origin::Unknown;
        }
        for stmt in view.statements {
            if let StmtKind::BorrowPlace { place, kind: BorrowKind::Mut | BorrowKind::TwoPhase | BorrowKind::Out, .. }
                | StmtKind::Assign { value: Value::RawAddress { place, .. }, .. } = stmt.kind
            {
                *states.get_mut(place_of(place)?.local.index()).ok_or_else(bad)? = Origin::Unknown;
            }
            if let StmtKind::BorrowPlace { dest, .. } | StmtKind::MakeClosure { dest, .. }
                | StmtKind::CallPoly { dest: Some(dest), .. } | StmtKind::Intrinsic { dest: Some(dest), .. }
                | StmtKind::SetDiscriminant { place: dest, .. } = stmt.kind
            {
                *states.get_mut(place_of(dest)?.local.index()).ok_or_else(bad)? = Origin::Unknown;
            }
            let (dest, value) = if let StmtKind::Assign { dest, value } = stmt.kind {
                (dest, value)
            } else if let StmtKind::LoadPlace { dest, place } | StmtKind::MovePlace { dest, place } = stmt.kind {
                (dest, Value::Use(Operand::Copy(place)))
            } else if let StmtKind::StorePlace { place, value } = stmt.kind {
                (place, Value::Use(value))
            } else {
                continue;
            };
            let to = place_of(dest)?;
            let target = states.get_mut(to.local.index()).ok_or_else(bad)?;
            if to.parent.is_some() {
                *target = Origin::Unknown;
            } else if pointer(to.ty) {
                if let Value::Use(Operand::Copy(id) | Operand::Move(id)) = value {
                    let from = place_of(id)?;
                    if from.parent.is_none() && pointer(from.ty) {
                        copies.push_in((from.local.index(), to.local.index()));
                    } else {
                        *target = Origin::Unknown;
                    }
                } else if let Value::Cast { kind: CastKind::ReifyFnPointer | CastKind::ClosureFnPointer, operand, .. } = value {
                    let ty = match operand {
                        Operand::Copy(id) | Operand::Move(id) => place_of(id)?.ty,
                        Operand::Const(id) => view.consts.get(id.index()).ok_or_else(bad)?.ty,
                    };
                    target.join(Origin::Reified(ty));
                } else {
                    *target = Origin::Unknown;
                }
            }
        }
        // Every seed reaches every destination along a simple path within
        // locals.len() rounds, even for reverse-ordered cyclic copies.
        let mut changed = true;
        for _ in 0..states.len().saturating_add(2) {
            changed = false;
            for &(src, dst) in copies.as_slice() {
                let incoming = *states.get(src).ok_or_else(bad)?;
                changed |= states.get_mut(dst).ok_or_else(bad)?.join(incoming);
            }
            if !changed { break; }
        }
        if changed {
            states.fill(Origin::Unknown);
        }
    }
    if orders.is_empty() && !sources.iter().any(|s| matches!(s, Origin::Known(_) | Origin::Reified(_))) {
        return Ok(callbacks);
    }

    // VerifiedAirBody deliberately exposes immutable columns. Rebuild only
    // bodies needing a projection, retaining the Stage A reference and asm tables.
    let mut builder = guard(AirBodyBuilder::new(PortableTys::new()), output);
    let b = &mut builder.0;
    b.metadata = view.metadata;
    b.flags = view.flags;
    b.origins = view.origins;
    b.lir.head = view.lir.head;
    with alloc = output {
        for &id in view.tys.list_words() {
            b.tys.push_list(&[AirTy(id)]);
        }
        for (index, _) in (0u32..).zip(view.tys.words()) {
            let ty = view.tys.get(AirTy(index)).ok_or_else(bad)?;
            let copy = if let PortableTy::ConstValue { ty, bits } = ty {
                b.tys.push_const(ty, view.tys.const_bits(bits).ok_or_else(bad)?)
            } else {
                b.tys.push(ty)
            };
            if copy.0 != index { return Err(bad()); }
        }
        b.refs.extend_from_slice(view.refs);
        b.local_items.extend_from_slice(view.local_items);
        b.data.extend_from_slice(view.data);
        b.locals.extend_from_slice(view.locals);
        b.places.extend_from_slice(view.places);
        b.consts.extend_from_slice(view.consts);
        b.callees.extend_from_slice(view.callees);
        b.blocks.extend_from_slice(view.blocks);
        b.statements.extend_from_slice(view.statements);
        b.operands.extend_from_slice(view.operands);
        b.asm_outputs.extend_from_slice(view.asm_outputs);
        b.cases.extend_from_slice(view.cases);
        b.loans.extend_from_slice(view.loans);
        b.subsets.extend_from_slice(view.subsets);
        b.lir.refs.extend_from_slice(view.lir.refs);
        b.lir.asms.extend_from_slice(view.lir.asms);
        b.lir.asm_pieces.extend_from_slice(view.lir.asm_pieces);
        b.lir.asm_operands.extend_from_slice(view.lir.asm_operands);
        b.lir.asm_text.extend_from_slice(view.lir.asm_text);
    }
    for place in b.places.as_mut_slice() {
        if place.parent.is_some() || !pointer(place.ty) { continue; }
        let callback = match sources.as_slice().get(place.local.index()).copied() {
            Some(Origin::Known(row)) => Callback::Bound(row),
            Some(Origin::Reified(ty)) => Callback::Reified(ty),
            Some(Origin::Unknown | Origin::Unset) | None => continue,
        };
        // Multiple root places must agree with their single local declaration.
        let local = b.locals.as_mut_slice().get_mut(place.local.index()).ok_or_else(bad)?;
        if local.ty != place.ty {
            place.ty = local.ty;
            continue;
        }
        let ty = with alloc = output { b.tys.push(view.tys.get(place.ty).ok_or_else(bad)?) };
        if ty.index() != air.ground_types.len() { return Err(bad()); }
        callbacks.push_in((ty, callback));
        let ground = *air.ground_types.get(place.ty.index()).ok_or_else(bad)?;
        air.ground_types.push(ground);
        place.ty = ty;
        local.ty = ty;
    }
    let mut omitted = None;
    for stmt in b.statements.as_mut_slice() {
        if orders.is_empty() || stmt.span.hi != u32::MAX { continue; }
        let index = usize::try_from(stmt.span.lo).map_err(|_| bad())?;
        let (span, expected, order) = orders.get(index).ok_or_else(bad)?;
        stmt.span.lo = span.start;
        stmt.span.hi = span.end;
        let (StmtKind::CallPoly { callee, args, .. } | StmtKind::TailCall { callee, args }
            | StmtKind::Intrinsic { callee, args, .. }) = &mut stmt.kind else { continue };
        // Synthesized calls such as Provide::provide inherit the enclosing expression's span.
        let target = air.callees.get(callee.index()).ok_or_else(bad)?;
        let blaze_build::CalleeTarget::Direct(instance) = target else { continue };
        if instance.item != *expected { continue; }
        let source = view.operands.get(args.range()).ok_or_else(bad)?;
        if source.len() != order.iter().flatten().count() { return Err(bad()); }
        // call_events numbers explicit operands consecutively for bounds,
        // substitutions and recursion. Reserve each hole in this scan-only
        // range with a unit constant. It carries no pointer or decrease facts
        // and cannot certify an unknown default callback as pure.
        if order.len() != source.len() {
            let padding = if let Some(op) = omitted {
                op
            } else {
                let unit = ground.intern(PNode::Tuple(blaze_typeck::List::EMPTY)).map_err(BuildError::Erasure)?;
                let ty = with alloc = output { b.tys.push(PortableTy::Unit) };
                if ty.index() != air.ground_types.len() { return Err(bad()); }
                air.ground_types.push(unit);
                let id = ConstId(u32::try_from(b.consts.len()).map_err(|_| bad())?);
                with alloc = output { b.consts.push(ConstDecl { ty, kind: ConstKind::Scalar { bits: 0 } }); }
                omitted = Some(Operand::Const(id));
                Operand::Const(id)
            };
            args.start = u32::try_from(b.operands.len()).map_err(|_| bad())?;
            args.end = args.start.checked_add(u32::try_from(order.len()).map_err(|_| bad())?).ok_or_else(bad)?;
            with alloc = output { b.operands.try_resize(args.range().end, padding) }.map_err(|cause| {
                BuildError::Erasure(blaze_typeck::CheckError::Limit(blaze_typeck::Limit::Allocation(cause)))
            })?;
        }
        let formal = b.operands.as_mut_slice().get_mut(args.range()).ok_or_else(bad)?;
        for (dest, &slot) in formal.iter_mut().zip(order.iter()) {
            if let Some(index) = slot {
                *dest = *source.get(index).ok_or_else(bad)?;
            }
        }
    }
    let mut projected = LinearGuard::dismiss(builder).0.finish();
    let result = projected.check();
    core::mem::replace(&mut air.body, projected).drop_with(output);
    result.map_err(BuildError::AirBody)?;
    Ok(callbacks)
}

fn lower_effect_ir<'n, 'a, S: NamesSource<'n>>(
    r: &mut Records<'_, 'n, S>,
    body: &Body<'n>,
    done: &blaze_typeck::Checked<'_>,
    closure: Option<blaze_typeck::ExprId>,
    alloc: Alloc<'a>,
) -> Result<EffectAir<'a>, EffectLowerError> {
    // AIR uses these definitions to express overloaded operators and closure calls.
    let deref_fns = [
        ensure_lang_trait_fn(r, "deref", "deref"),
        ensure_lang_trait_fn(r, "deref_mut", "deref_mut"),
    ];
    let index_fns = [
        ensure_lang_trait_fn(r, "index", "index"),
        ensure_lang_trait_fn(r, "index_mut", "index_mut"),
    ];
    let fn_trait_methods = [
        ensure_lang_trait_fn(r, "fn", "call"),
        ensure_lang_trait_fn(r, "fn_mut", "call_mut"),
        ensure_lang_trait_fn(r, "fn_once", "call_once"),
    ];
    let drop = ensure_lang_trait_fn(r, "drop", "drop");
    let _drop_with = ensure_lang_trait_fn(r, "blaze_drop_with", "drop_with");

    let mut slot = r.store.round_scratch.take();
    let result = with_round_scratch(&mut slot, |scratch| {
        lower_effect_ir_in(r, body, done, closure, alloc, scratch, deref_fns, index_fns, fn_trait_methods, drop)
    });
    r.store.round_scratch = slot;
    result.map_err(EffectLowerError::Frame)?
}

fn lower_effect_ir_in<'n, 'a, S: NamesSource<'n>>(
    r: &mut Records<'_, 'n, S>,
    body: &Body<'n>,
    done: &blaze_typeck::Checked<'_>,
    closure: Option<blaze_typeck::ExprId>,
    output: Alloc<'a>,
    alloc: Alloc<'_>,
    deref_fns: [Option<Ck>; 2],
    index_fns: [Option<Ck>; 2],
    fn_trait_methods: [Option<Ck>; 3],
    drop: Option<Ck>,
) -> Result<EffectAir<'a>, EffectLowerError> {
    let layout = super::types::target_layout(r.names, body.module)
        .map_err(|what| blaze_build::BuildError::Malformed { what })?;
    let lview = body.lowered.view();
    let t = body.typeck.view(blaze_typeck::PTys::EMPTY);
    let done_tys = done.types.view();

    let mut ints = Covariant::new(Vec::new(), alloc);
    let mut floats = Covariant::new(Vec::new(), alloc);
    let mut owned_strs = Covariant::new(Vec::new(), alloc);
    for (e, x) in t.exprs.iter().enumerate() {
        let blaze_typeck::Expr::Lit(lit) = x else { continue };
        let id = t.source_expr(ExprId(u32::try_from(e).map_err(|_| blaze_build::BuildError::Malformed {
            what: "an effect AIR expression index",
        })?));
        let Some(text) = lview.expr_range(id).ok().and_then(|rg| lview.text_at(rg).ok()) else { continue };
        match lit {
            blaze_typeck::Lit::Int(_) => {
                if let Some(v) = crate::front_words::int_value(text) {
                    with alloc = alloc { ints.push((id, v)); }
                }
            }
            blaze_typeck::Lit::Char => {
                if let Some(v) = crate::front_words::int_value(text) {
                    with alloc = alloc { ints.push((id, v)); }
                }
            }
            blaze_typeck::Lit::Float(_) => {
                if let Some(bits) = done.expr_ty.get(e).and_then(|&ty| parse_effect_float(text, ty, done_tys, alloc)) {
                    with alloc = alloc { floats.push((id, bits)); }
                }
            }
            blaze_typeck::Lit::Str | blaze_typeck::Lit::ByteStr(_) | blaze_typeck::Lit::CStr => {
                if let Some(bytes) = crate::front_words::string_bytes(text, alloc) {
                    with alloc = alloc { owned_strs.push((id, bytes)); }
                }
            }
            blaze_typeck::Lit::Bool(_) => {}
        }
    }

    let mut int_pats = Covariant::new(Vec::new(), alloc);
    let mut float_pats = Covariant::new(Vec::new(), alloc);
    let mut owned_str_pats = Covariant::new(Vec::new(), alloc);
    for (p, x) in t.pats.iter().enumerate() {
        let (blaze_typeck::Pat::Lit(lit) | blaze_typeck::Pat::NegLit(lit)) = x else { continue };
        let id = t.source_pat(PatId(u32::try_from(p).map_err(|_| blaze_build::BuildError::Malformed {
            what: "an effect AIR pattern index",
        })?));
        let Some(text) = lview.pat_range(id).ok().and_then(|rg| lview.text_at(rg).ok()) else { continue };
        match lit {
            blaze_typeck::Lit::Int(_) | blaze_typeck::Lit::Char => {
                if let Some(v) = crate::front_words::int_value(text) {
                    with alloc = alloc { int_pats.push((id, v)); }
                }
            }
            blaze_typeck::Lit::Float(_) => {
                let mag = text.trim().trim_start_matches('-').trim();
                if let Some(bits) = done.pat_ty.get(p).and_then(|&ty| parse_effect_float(mag, ty, done_tys, alloc)) {
                    with alloc = alloc { float_pats.push((id, bits)); }
                }
            }
            blaze_typeck::Lit::Str | blaze_typeck::Lit::ByteStr(_) => {
                if let Some(bytes) = crate::front_words::string_bytes(text, alloc) {
                    with alloc = alloc { owned_str_pats.push((id, bytes)); }
                }
            }
            blaze_typeck::Lit::CStr | blaze_typeck::Lit::Bool(_) => {}
        }
    }

    let mut strs = with alloc = alloc { Covariant::new(Vec::with_capacity(owned_strs.len()), alloc) };
    for (id, bytes) in owned_strs.iter() {
        with alloc = alloc { strs.push((*id, bytes.as_slice())); }
    }
    let mut str_pats = with alloc = alloc { Covariant::new(Vec::with_capacity(owned_str_pats.len()), alloc) };
    for (id, bytes) in owned_str_pats.iter() {
        with alloc = alloc { str_pats.push((*id, bytes.as_slice())); }
    }

    (|| {
        let spell = Spelling::of(&lview).map_err(|_| blaze_build::BuildError::Malformed {
            what: "an effect AIR body without its spelling",
        })?;
        let scope = body.scope(&spell);
        let head = r.store.fns.get(&body.owner).ok_or(blaze_build::BuildError::MissingRecord { item: body.owner })?;
        let sig = head.fn_sig(r.store.fn_output(body.owner).unwrap_or(head.output), r.store.tys.view());
        let body_tys = body.tys.view(&r.store.tys).map_err(EffectLowerError::TypeTable)?;
        let view = body.typeck.view(body_tys);
        let mut ground = blaze_typeck::PortableTys::new_in(output);
        let mut args = Covariant::new(Vec::new(), alloc);
        let count = head.parent.checked_add(head.own).ok_or(blaze_build::BuildError::Malformed {
            what: "the effect AIR generic count",
        })?;
        let mut closure_tys = blaze_typeck::PortableTys::new_in(alloc);
        let mut closures = Covariant::new(with alloc = alloc { Vec::with_capacity(done.closures.len()) }, alloc);
        for ordinal in 0..done.closures.len() {
            let ordinal = u32::try_from(ordinal).map_err(|_| blaze_build::BuildError::Malformed {
                what: "the effect AIR closure ordinal",
            })?;
            let facts = blaze_build::layout::closure_facts(&view, done, ordinal, count, &mut closure_tys, alloc)?;
            with alloc = alloc { closures.push(facts); }
        }
        let facts = EffectLowerFacts {
            records: r, scope: &scope, owner: body.owner, closure_tys: closure_tys.view(), closures: &closures,
            ints: &ints, floats: &floats, strings: &strs,
            int_pats: &int_pats, float_pats: &float_pats, string_pats: &str_pats,
            deref: deref_fns, index: index_fns, fn_traits: fn_trait_methods, drop,
        };
        let consts = super::by_origin::const_params_of(r.names, r.keys, r.store, body.owner)
            .map_err(|_| blaze_build::BuildError::MissingRecord { item: body.owner })?;
        for param in 0..count {
            let node = if consts.binary_search_by_key(&param, |&(index, _)| index).is_ok() {
                PNode::ConstParam(param)
            } else {
                PNode::Param(param)
            };
            let ty = ground.intern(node).map_err(|_| blaze_build::BuildError::Malformed {
                what: "an effect AIR generic parameter",
            })?;
            with alloc = alloc { args.push(ty); }
        }
        let mut subst = blaze_build::Subst { args: &args, ground: &mut ground, scratch: alloc };
        // Multiple calls (especially macro expansions) can share a source
        // range and a callee. Carry a dense plan index through AIR lowering
        // and restore every affected statement's real span before scanning.
        let mut orders = crate::guarded::OwnedVec::new_in(alloc);
        let mut ranges = crate::guarded::OwnedVec::new_in(alloc);
        super::borrows::visit_reordered_calls(r, body, view, done, Some, alloc, |call, _, key, plan| {
            let bad = || CheckFail::Check {
                owner: body.owner,
                error: blaze_typeck::CheckError::Malformed(blaze_typeck::Malformed::Expr(call)),
            };
            if orders.is_empty() {
                if view.expr_ranges.iter().chain(view.pat_ranges).any(|r| r.end == u32::MAX) {
                    return Err(bad());
                }
                ranges.extend_from_slice_in(view.expr_ranges);
            }
            let range = ranges.as_mut_slice().get_mut(call.ix()).ok_or_else(bad)?;
            let index = u32::try_from(orders.len()).map_err(|_| bad())?;
            let receiver = usize::from(matches!(view.exprs.get(call.ix()), Some(blaze_typeck::Expr::MethodCall { .. })));
            let mut order = crate::guarded::OwnedVec::new_in(alloc);
            order.extend_in((0..receiver).map(Some));
            for &source in plan.param_to_source.iter() {
                order.push_in(if source == usize::MAX {
                    None
                } else {
                    Some(receiver.checked_add(source).ok_or_else(bad)?)
                });
            }
            orders.push_in((*range, key, order));
            *range = blaze_typeck::Range { start: index, end: u32::MAX };
            Ok(())
        }).map_err(EffectLowerError::Binding)?;
        let view = blaze_typeck::BodyView {
            expr_ranges: if orders.is_empty() { view.expr_ranges } else { ranges.as_slice() },
            ..view
        };
        let air = match closure {
            None => blaze_build::lower_checked_to_air(&view, done, &sig, &mut subst, &facts, output),
            Some(expr) => {
                let position = done.closures.column::<0>().iter().position(|&id| id == expr)
                    .ok_or(blaze_build::BuildError::Malformed { what: "the effect AIR closure ordinal" })?;
                let &(which, _, _) = closures.as_slice().get(position)
                    .ok_or(blaze_build::BuildError::Malformed { what: "the effect AIR closure facts" })?;
                blaze_build::lower_closure_to_air(&view, done, expr, which, &mut subst, &facts, output)
            }
        }?;
        let mut air = Covariant::new(air, output);
        let bounds = if closure.is_none() { head.fn_ptr_effects.as_slice() } else { &[] };
        let callbacks = project_effect_operands(&mut air, &mut ground, bounds, orders.as_slice(), alloc, output)?;
        let verified = air.body.verify().map_err(blaze_build::BuildError::AirBody)?;
        let view = verified.view();
        use blaze_typeck::typed_body::{Callee, StmtKind};
        let mut calls = Covariant::new(Vec::new(), output);
        for (&callee, target) in view.callees.iter().zip(&air.callees) {
            if let (
                Callee::FnItem { args, .. } | Callee::Method { args, .. } | Callee::Intrinsic { args, .. },
                blaze_build::CalleeTarget::Direct(instance),
            ) = (callee, target) {
                with alloc = output { calls.push((args, instance.args)); }
            }
        }
        let mut drops = Covariant::new(Vec::new(), output);
        for row in view.statements {
            if let StmtKind::DropWith { place, ctx, .. } = row.kind {
                let place = view.places.get(place.index())
                    .ok_or(blaze_build::BuildError::Malformed { what: "effect AIR drop place" })?.ty;
                let context = view.locals.get(ctx.index())
                    .ok_or(blaze_build::BuildError::Malformed { what: "effect AIR drop context" })?.ty;
                let place_ty = air.ground_types.get(place.index())
                    .ok_or(blaze_build::BuildError::Malformed { what: "effect AIR drop place type" })?;
                let context_ty = air.ground_types.get(context.index())
                    .ok_or(blaze_build::BuildError::Malformed { what: "effect AIR drop context type" })?;
                let args = ground.intern_list(&[*place_ty, *context_ty])
                    .map_err(|_| blaze_build::BuildError::Malformed { what: "effect AIR contextual drop arguments" })?;
                with alloc = output { drops.push(((place, context), args)); }
            }
        }
        Ok(EffectAir { layout, air, ground, calls, drops, callbacks })
    })()
}

fn ensure_effect_item<'n, S: NamesSource<'n>>(r: &mut Records<'_, 'n, S>, key: blaze_typeck::ItemKey) -> Result<(), EffectBodyRefusal> {
    if blaze_build::synthetic_item::is_synthetic_item_key(key) {
        return Ok(());
    }
    let want = super::fill::want_of_key(r.names, r.keys, key).map_err(EffectBodyRefusal::Want)?;
    r.store.ensure(r.names, r.keys, want).map_err(EffectBodyRefusal::Head)
}

/// Whether `ty` in `tys` is completely ground (contains no type/const parameters, aliases,
/// opaques, `dyn`, inference holes, or errors) and within `MAX_STATIC_CELL_DEPTH`.
fn is_store_ty_ground(tys: blaze_typeck::PTys<'_>, ty: blaze_typeck::PTy, depth: usize) -> bool {
    use blaze_typeck::PNode;
    if depth >= MAX_STATIC_CELL_DEPTH {
        return false;
    }
    let Some(&node) = tys.get(ty) else {
        return false;
    };
    let list_ground = |l: blaze_typeck::List| {
        tys.list(l)
            .ok()
            .is_some_and(|es| es.iter().all(|&e| is_store_ty_ground(tys, e, depth + 1)))
    };
    match node {
        PNode::Bool
        | PNode::Char
        | PNode::Int(_)
        | PNode::Uint(_)
        | PNode::Float(_)
        | PNode::Str
        | PNode::Never
        | PNode::Foreign(_) => true,
        PNode::ConstValue { ty: cty, .. } => is_store_ty_ground(tys, cty, depth + 1),
        PNode::Ref(_, a) | PNode::OutRef(a) | PNode::Ptr(_, a) | PNode::Slice(a) => is_store_ty_ground(tys, a, depth + 1),
        PNode::Array(a, len) => is_store_ty_ground(tys, a, depth + 1) && is_store_ty_ground(tys, len, depth + 1),
        PNode::Pat(a, r) => is_store_ty_ground(tys, a, depth + 1) && list_ground(r),
        PNode::Tuple(l)
        | PNode::Record(_, l)
        | PNode::Union(l)
        | PNode::Adt(_, l)
        | PNode::FnDef(_, l)
        | PNode::FnPtr(l, _)
        | PNode::Closure { args: l, .. }
        | PNode::Coroutine { args: l, .. } => list_ground(l),
        PNode::Param(_)
        | PNode::ConstParam(_)
        | PNode::Alias { .. }
        | PNode::Opaque(_, _)
        | PNode::Dynamic(_)
        | PNode::ExTrait(_, _)
        | PNode::ExProj { .. }
        | PNode::ExAuto(_)
        | PNode::Future(..)
        | PNode::Infer
        | PNode::Error => false,
    }
}

/// Nesting depth of `ty` in `tys`, capped at `MAX_INST_TY_DEPTH + 1`.
fn store_ty_depth(tys: blaze_typeck::PTys<'_>, ty: blaze_typeck::PTy, depth: usize) -> usize {
    use blaze_typeck::PNode;
    if depth > MAX_INST_TY_DEPTH {
        return depth;
    }
    let Some(&node) = tys.get(ty) else {
        return MAX_INST_TY_DEPTH + 1;
    };
    let max_list = |l: blaze_typeck::List| {
        tys.list(l)
            .ok()
            .map_or(MAX_INST_TY_DEPTH + 1, |es| {
                es.iter().map(|&e| store_ty_depth(tys, e, depth + 1)).max().unwrap_or(depth)
            })
    };
    match node {
        PNode::Ref(_, a) | PNode::OutRef(a) | PNode::Ptr(_, a) | PNode::Slice(a) | PNode::ConstValue { ty: a, .. } => {
            store_ty_depth(tys, a, depth + 1)
        }
        PNode::Array(a, len) => store_ty_depth(tys, a, depth + 1).max(store_ty_depth(tys, len, depth + 1)),
        PNode::Pat(a, r) => store_ty_depth(tys, a, depth + 1).max(max_list(r)),
        PNode::Tuple(l)
        | PNode::Record(_, l)
        | PNode::Union(l)
        | PNode::Adt(_, l)
        | PNode::FnDef(_, l)
        | PNode::FnPtr(l, _)
        | PNode::Closure { args: l, .. }
        | PNode::Coroutine { args: l, .. }
        | PNode::Alias { args: l, .. }
        | PNode::Opaque(_, l)
        | PNode::Dynamic(l) => max_list(l),
        PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_)
        | PNode::Str | PNode::Never | PNode::Future(..) | PNode::Param(_) | PNode::Infer
        | PNode::Error | PNode::ConstParam(_) | PNode::ExTrait(..) | PNode::ExProj { .. }
        | PNode::ExAuto(_) | PNode::Foreign(_) => depth,
    }
}

fn store_ty_shape(tys: blaze_typeck::PTys<'_>, mut ty: blaze_typeck::PTy) -> Option<blaze_typeck::Shape> {
    use blaze_typeck::{PNode, Shape};
    for _ in 0..MAX_STATIC_CELL_DEPTH {
        match *tys.get(ty)? {
            PNode::Pat(inner, _) => ty = inner,
            PNode::Bool => return Some(Shape::Bool),
            PNode::Char => return Some(Shape::Char),
            PNode::Int(i) => return Some(Shape::Int(i)),
            PNode::Uint(u) => return Some(Shape::Uint(u)),
            PNode::Float(f) => return Some(Shape::Float(f)),
            PNode::Str => return Some(Shape::Str),
            PNode::Never => return Some(Shape::Never),
            PNode::Tuple(l) => return Some(Shape::Tuple(u32::try_from(tys.list(l).ok()?.len()).ok()?)),
            PNode::Ref(m, _) => return Some(Shape::Ref(m)),
            PNode::OutRef(_) => return Some(Shape::OutRef),
            PNode::Ptr(m, _) => return Some(Shape::Ptr(m)),
            PNode::Array(..) => return Some(Shape::Array),
            PNode::Slice(_) => return Some(Shape::Slice),
            PNode::Adt(k, _) => return Some(Shape::Adt(k)),
            PNode::FnDef(k, _) => return Some(Shape::FnDef(k)),
            PNode::Closure { .. } => return Some(Shape::Closure),
            PNode::Opaque(k, _) => return Some(Shape::Opaque(k)),
            PNode::Foreign(k) => return Some(Shape::Foreign(k)),
            PNode::Record(..) | PNode::Union(_) | PNode::FnPtr(..) | PNode::Future(..)
            | PNode::Coroutine { .. } | PNode::Param(_) | PNode::Alias { .. } | PNode::Infer
            | PNode::Error | PNode::ConstValue { .. } | PNode::ConstParam(_) | PNode::Dynamic(_)
            | PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::ExAuto(_) => return None,
        }
    }
    None
}

fn is_allocator_trait<'n, S: NamesSource<'n>>(r: &Records<'_, 'n, S>, crates: EffectCrates, trait_key: blaze_typeck::ItemKey) -> bool {
    let Some(lib) = r.keys.library_in(r.names, trait_key) else {
        return false;
    };
    if crates.core != Some(lib.crate_prefix())
        || r.names.name_of(lib) != Some("Allocator")
    {
        return false;
    }
    let shown = super::item_shown::ItemShown::of(r.names, r.keys, trait_key);
    shown.path() == Some("core::alloc::Allocator")
}

fn is_pure_try_or_from_residual<'n, S: NamesSource<'n>>(
    r: &Records<'_, 'n, S>,
    crates: EffectCrates,
    trait_key: blaze_typeck::ItemKey,
    method_name: &str,
    store_args: &[blaze_typeck::PTy],
) -> bool {
    let Some(lib) = r.keys.library_in(r.names, trait_key) else {
        return false;
    };
    let trait_name = r.names.name_of(lib);
    if !matches!(
        (trait_name, method_name),
        (Some("Try"), "branch") | (Some("FromResidual"), "from_residual")
    ) {
        return false;
    }
    let shown = super::item_shown::ItemShown::of(r.names, r.keys, trait_key);
    let tys = r.store.tys.view();
    let Some(&self_ty) = store_args.first() else {
        return false;
    };
    let Some(blaze_typeck::PNode::Adt(self_adt, self_list)) = tys.get(self_ty).copied() else {
        return false;
    };
    let Some(self_lib) = r.keys.library_in(r.names, self_adt) else {
        return false;
    };
    if crates.core != Some(lib.crate_prefix())
        || self_lib.crate_prefix() != lib.crate_prefix()
    {
        return false;
    }
    let self_path = super::item_shown::ItemShown::of(r.names, r.keys, self_adt);
    match (shown.path(), method_name) {
        (Some("core::ops::try_trait::Try"), "branch") => {
            matches!(self_path.path(), Some("core::option::Option" | "core::result::Result"))
        }
        (Some("core::ops::try_trait::FromResidual"), "from_residual") => match self_path.path() {
            Some("core::option::Option") => true,
            Some("core::result::Result") => {
                let Some(&res_ty) = store_args.get(1) else {
                    return false;
                };
                let Some(blaze_typeck::PNode::Adt(res_adt, res_list)) = tys.get(res_ty).copied() else {
                    return false;
                };
                if res_adt != self_adt {
                    return false;
                }
                let Ok(self_args) = tys.list(self_list) else {
                    return false;
                };
                let Ok(res_args) = tys.list(res_list) else {
                    return false;
                };
                self_args.get(1).is_some() && self_args.get(1) == res_args.get(1)
            }
            Some(_) | None => false,
        },
        (Some(_), _) | (None, _) => false,
    }
}

fn effect_trait_member<'a, 'n, S: NamesSource<'n>>(
    r: &'a Records<'_, 'n, S>,
    callee: Ck,
) -> Option<(Ck, &'a str)> {
    let super::keys::Origin::Member { container, kind: MemberKind::Fn, name } = r.keys.origin(callee)? else {
        return None;
    };
    if super::heads::is_trait_container(r.names, r.keys, r.store, *container) {
        Some((*container, name))
    } else {
        None
    }
}

/// Resolves a call `(callee, store_args)` whose arguments already live in `r.store.tys`:
/// - When `callee` is a trait method and all trait arguments are ground, delegates to
///   [`super::check::resolve_instance_with_scratch`] (handling impl selection, specialization ancestors,
///   and trait default methods).
/// - When `callee` is a trait method whose `Self` has a concrete outer shape containing a generic
///   parameter (e.g. `Vec<T, A>` inside a generic body), selects the unique matching impl across
///   the shape and blanket buckets if exactly one exists (filtering by concrete outer shapes of
///   both `Self` and `trait_args`).
/// - Interns bounded, non-trivial specialized type arguments into `r.store.tys` so callees like
///   `Option::map`, `slice::contains`, and `box_new_uninit` see concrete arguments.
fn resolve_effect_call<'n, 'a, S: NamesSource<'n>>(
    r: &mut Records<'_, 'n, S>,
    crates: EffectCrates,
    callee: blaze_typeck::ItemKey,
    store_args: &[blaze_typeck::PTy],
    inst_args_cache: &mut Map<Covariant<'a, Vec<blaze_typeck::PTy>>, blaze_typeck::List>,
    inst_counts: &mut Map<blaze_typeck::ItemKey, usize>,
    alloc: Alloc<'a>,
    scratch: Alloc<'_>,
) -> ResolvedCallEntry {
    let trait_origin = effect_trait_member(r, callee).map(|(container, name)| {
        let name = Covariant::new(with alloc = scratch { String::from_str(name) }, scratch);
        (container, name)
    });

    let mut resolved_item = callee;
    let impl_args;
    let mut resolved_args = store_args;
    let mut resolved_method = trait_origin.is_none();
    let mut is_allocator = false;

    if let Some((trait_key, method_name)) = trait_origin {
        if is_pure_try_or_from_residual(r, crates, trait_key, &method_name, store_args) {
            return ResolvedCallEntry {
                item: callee,
                args: None,
                is_allocator: false,
                resolved_method: true,
                pure_override: true,
            };
        }
        is_allocator = is_allocator_trait(r, crates, trait_key);
        let all_ground = !store_args.is_empty()
            && store_args.iter().all(|&t| is_store_ty_ground(r.store.tys.view(), t, 0));
        if all_ground {
            match super::check::resolve_instance_with_scratch(r, callee, store_args, scratch) {
                Ok(Some((impl_item, selected))) => {
                    resolved_item = impl_item;
                    impl_args = selected;
                    resolved_args = &impl_args;
                    resolved_method = true;
                }
                Ok(None) => {
                    let ready = ensure_effect_item(r, callee).is_ok();
                    if ready && r.store.fns.get(&callee).is_some_and(|h| h.has_body) {
                        resolved_method = true;
                    }
                }
                Err(_) => {}
            }
        }
        if let Some((shape, shape_impls, param_impls)) = store_args.first().filter(|_| !resolved_method).and_then(|&self_ty| {
            let shape = store_ty_shape(r.store.tys.view(), self_ty)?;
            let shape_impls = super::check::answer_impls(r, trait_key, shape)?;
            let param_impls = super::check::answer_impls(r, trait_key, blaze_typeck::Shape::Param)?;
            Some((shape, shape_impls, param_impls))
        }) {
            let mut unique: Option<blaze_typeck::ItemKey> = None;
            let mut ambiguous = false;
            let tys = r.store.tys.view();
            for &imp in shape_impls.iter().chain(param_impls.iter()) {
                let Some(head) = r.store.impls.get(&imp) else {
                    continue;
                };
                if head.trait_ != Some(trait_key) || head.polarity != blaze_typeck::ImplPolarity::Positive {
                    continue;
                }
                let head_shape = store_ty_shape(tys, head.self_ty);
                let compatible = match head_shape {
                    Some(hs) => hs == shape,
                    None => matches!(tys.get(head.self_ty), Some(blaze_typeck::PNode::Param(_))),
                };
                if !compatible {
                    continue;
                }
                if let Ok(head_targs) = tys.list(head.trait_args.list()) {
                    let mut args_ok = true;
                    for (&ha, &ca) in head_targs.iter().zip(store_args.iter().skip(1)) {
                        if matches!((store_ty_shape(tys, ha), store_ty_shape(tys, ca)), (Some(hs), Some(cs)) if hs != cs) {
                            args_ok = false;
                            break;
                        }
                    }
                    if !args_ok {
                        continue;
                    }
                }
                match unique {
                    None => unique = Some(imp),
                    Some(prev) if prev == imp => {}
                    Some(_) => {
                        ambiguous = true;
                        break;
                    }
                }
            }
            if let Some(imp) = unique.filter(|_| !ambiguous) {
                if let Some(impl_method) = r.keys.filed_member(imp, MemberKind::Fn, &method_name) {
                    resolved_item = impl_method;
                    resolved_args = &[];
                    resolved_method = true;
                } else {
                    let ready = ensure_effect_item(r, callee).is_ok();
                    if ready && r.store.fns.get(&callee).is_some_and(|h| h.has_body) {
                        resolved_args = &[];
                        resolved_method = true;
                    }
                }
            }
        }
    }

    if ensure_effect_item(r, resolved_item).is_err() {
        resolved_method = false;
    }

    let tys = r.store.tys.view();
    let has_concrete_arg = resolved_args.iter().any(|&t| {
        !matches!(tys.get(t), Some(blaze_typeck::PNode::Param(_) | blaze_typeck::PNode::ConstParam(_)))
    });
    let shallow = resolved_args
        .iter()
        .all(|&t| store_ty_depth(tys, t, 0) <= MAX_INST_TY_DEPTH);
    let interned_args = if !resolved_args.is_empty() && has_concrete_arg && shallow {
        if let Some(&existing) = inst_args_cache.get(resolved_args) {
            Some(existing)
        } else {
            let count = inst_counts.get(&resolved_item).copied().unwrap_or(0);
            if let Some(Ok(list)) = (count < MAX_INSTS_PER_ITEM).then(|| r.store.tys.intern_list(resolved_args)) {
                let key_vec = Covariant::new(with alloc = alloc { Vec::from_slice(resolved_args) }, alloc);
                with alloc = alloc {
                    inst_args_cache.insert(key_vec, list);
                    inst_counts.insert(resolved_item, count + 1);
                }
                Some(list)
            } else {
                None
            }
        }
    } else {
        None
    };

    ResolvedCallEntry {
        item: resolved_item,
        args: interned_args,
        is_allocator,
        resolved_method,
        pure_override: false,
    }
}

fn with_effect_scratch<'r, 'n, 'a, S: NamesSource<'n>, R>(
    r: &mut Records<'r, 'n, S>,
    diagnostics: &mut Vec<BodyDiagnostic<'a>>,
    alloc: Alloc<'a>,
    f: impl FnOnce(&mut Records<'r, 'n, S>, Alloc<'_>) -> R,
) -> Option<R> {
    let mut slot = r.store.round_scratch.take();
    let result = with_round_scratch(&mut slot, |scratch| f(r, scratch));
    r.store.round_scratch = slot;
    match result {
        Ok(value) => Some(value),
        Err(error) => {
            effect_scratch_error(diagnostics, error, alloc);
            None
        }
    }
}

fn effect_scratch_error<'a>(
    diagnostics: &mut Vec<BodyDiagnostic<'a>>,
    error: blaze_mem::MemError,
    alloc: Alloc<'a>,
) {
    with alloc = alloc { diagnostics.push(BodyDiagnostic {
        code: EFFECT_CODE,
        text: format_covariant(alloc, format_args!("effect check could not reserve scratch frame: {error:?}")),
        start: 0,
        end: 0,
        notes: Covariant::new(Vec::new(), alloc),
    }); }
}

/// Check effect contracts for a cleanly typed body.
///
/// Legacy unmarked bodies with no generic effect bounds to check skip AIR lowering.
fn check_contracts<'n, 'a, S: NamesSource<'n>>(
    r: &mut Records<'_, 'n, S>,
    prepared: &Prepares<'n>,
    body: &Body<'n>,
    done: &blaze_typeck::Checked<'_>,
    verdict: &mut BodyVerdict<'a>,
    alloc: Alloc<'a>,
) {
    let diagnostics = &mut verdict.diagnostics;
    r.with_callee_facts(|r| {
        with alloc = alloc { run_effect_check_inner(r, prepared, body, done, diagnostics, &mut verdict.effect_witnesses); }
    });
}

/// Read written rows in checked ordinal order. Executable projection can renumber
/// expressions, so only the source ID may address ZIR.
fn collect_closure_rows<'n, S: NamesSource<'n>>(
    names: S,
    body: &Body<'n>,
    done: &blaze_typeck::Checked<'_>,
    rows: &mut OrderMap<EffectInst, blaze_effects::ItemRow>,
) -> Result<(), Why> using alloc: Alloc<'_> {
    use blaze_zir::body::form::{Closure, Expr};
    if done.closures.is_empty() {
        return Ok(());
    }
    let view = body.lowered.view();
    let typed = body.typeck.view(blaze_typeck::PTys::EMPTY);
    let edition = super::heads::effect_edition(names.crate_of(body.module).and_then(|id| names.blaze_edition(id)));
    for (ordinal, &expr) in done.closures.column::<0>().iter().enumerate() {
        let source = typed.source_expr(expr);
        let Expr::Closure { row } = view.expr(source)? else {
            return Err(Why::Unsupported("closure without a ZIR closure row", view.site(view.expr_range(source)?)?));
        };
        if let Some(index) = Closure::decode(view.row(row)?)?.effects {
            let ordinal = u32::try_from(ordinal)
                .map_err(|_| Why::Unsupported("closure ordinal out of range", blaze_surface::Range::new(0, 0)))?;
            let mut marks = blaze_effects::MarksReader::for_edition(edition);
            let _ = super::heads::read_effect_row(&view, view.effect_row(index)?, &mut marks)?;
            rows.insert(EffectInst::closure(body.owner, ordinal), marks.finish());
        }
    }
    Ok(())
}

fn run_effect_check_inner<'n, 'a, S: NamesSource<'n>>(
    r: &mut Records<'_, 'n, S>,
    prepared: &Prepares<'n>,
    body: &Body<'n>,
    done: &blaze_typeck::Checked<'_>,
    diagnostics: &mut Vec<BodyDiagnostic<'a>>,
    witnesses: &mut Vec<EffectWitness<'a>>,
) using alloc: Alloc<'a> {
    let Some(owner_head) = r.store.fns.get(&body.owner) else {
        return;
    };
    // Methods have no standalone library key. Their defining module carries the edition.
    let owner_blaze_edition = r.keys.library_in(r.names, body.owner)
        .and_then(|lib| r.names.crate_of(lib))
        .or_else(|| r.names.crate_of(body.module))
        .and_then(|owner_krate| r.names.blaze_edition(owner_krate));
    let declared = super::effects_driver::effective_declared(owner_head.authority.effects(), owner_blaze_edition);
    let has_owner_param_bounds = !owner_head.effect_type_params.is_empty();
    let has_any_bounded_callee = done
        .callees
        .column::<1>()
        .iter()
        .any(|k| r.store.fns.get(k).is_some_and(|f| !f.effect_type_params.is_empty() || !f.fn_ptr_effects.is_empty()));
    let all_trusted = matches!(
        declared,
        blaze_effects::ItemRow::Trusted { bound, trusted } if bound.union(trusted).contains(blaze_effects::EffectSet::HOST_ALL)
    );
    let mut closure_rows = Covariant::new(OrderMap::new(), alloc);
    if let Err(error) = collect_closure_rows(r.names, body, done, &mut closure_rows) {
        diagnostics.push(BodyDiagnostic {
            code: EFFECT_CODE,
            text: format_covariant(alloc, format_args!("could not read closure effect row: {error:?}")),
            start: 0,
            end: 0,
            notes: Covariant::new(Vec::new(), alloc),
        });
        return;
    }
    if (declared == blaze_effects::ItemRow::Unmarked || all_trusted)
        && !has_owner_param_bounds && !has_any_bounded_callee && closure_rows.is_empty()
    {
        return;
    }

    // Check each written contract even if its closure is never invoked. Only
    // this owner's rows are roots. Foreign rows added during solving are callees.
    let mut closure_roots = 0..closure_rows.len();
    let owner_inst = EffectInst::item(body.owner);
    let mut root_inst = owner_inst;
    let mut root_row = owner_head.authority.effects();
    let crates = EffectCrates::of(r);
    let unsafe_cell = r.index.lang("unsafe_cell").map(checker_of);
    let owned_box = r.index.lang("owned_box").map(checker_of);
    let non_null = r.index.lang("non_null").map(checker_of);
    let maybe_uninit = r.index.lang("maybe_uninit").map(checker_of);
    let manually_drop = r.index.lang("manually_drop").map(checker_of);
    let fn_trait_methods = [
        ensure_lang_trait_fn(r, "fn", "call"),
        ensure_lang_trait_fn(r, "fn_mut", "call_mut"),
        ensure_lang_trait_fn(r, "fn_once", "call_once"),
    ];
    let mut solver = Covariant::new(blaze_effects::Solver::new(), alloc);
    let mut last_need: Option<EffectNeed> = None;
    let mut cached_bodies = Covariant::new(Map::new(), alloc);
    let mut failed_heads = Covariant::new(Set::new(), alloc);
    let mut failed_adts = Covariant::new(Set::new(), alloc);
    let mut failed_statics = Covariant::new(Set::new(), alloc);
    let mut failed_bodies = Covariant::new(Map::new(), alloc);
    let mut const_scalars = Covariant::new(Map::new(), alloc);
    let mut resolved_calls = Covariant::new(Map::new(), alloc);
    let mut resolved_store_calls = Covariant::new(Map::new(), alloc);
    let mut inst_args_cache = Covariant::new(Map::new(), alloc);
    let mut inst_counts = Covariant::new(Map::new(), alloc);

    for _ in 0..MAX_EFFECT_ROUNDS {
        let outcome = {
            let Some(head) = r.store.fns.get(&body.owner) else {
                return;
            };
            let root_summary = FnEffectSummary {
                declared: root_row,
                param_effects: &head.effect_type_params,
                pointer_bounds: if root_inst == owner_inst { &head.fn_ptr_effects } else { &[] },
                inputs: if root_inst == owner_inst { &head.inputs } else { &[] },
                input_tys: r.store.tys.view(),
            };
            let provider = ProjectEffectProvider {
                r: &*r,
                crates,
                unsafe_cell,
                owned_box,
                non_null,
                maybe_uninit,
                manually_drop,
                fn_trait_methods,
                failed_heads: &failed_heads,
                failed_adts: &failed_adts,
                failed_statics: &failed_statics,
                failed_bodies: &failed_bodies,
                const_scalars: &const_scalars,
                resolved_calls: &resolved_calls,
                resolved_store_calls: &resolved_store_calls,
            };
            let mut bodies = ProjectEffectBodies {
                root_inst,
                closure_rows: &closure_rows,
                cached: &cached_bodies,
                failed_bodies: &failed_bodies,
                store: &r.store,
            };
            check_body_effects_with_solver(
                &mut solver, root_inst, done.callees.column::<1>(), root_summary,
                owner_blaze_edition, &provider, &mut bodies,
            )
        };
        if let EffectCheckOutcome::Need(need) = &outcome {
            if last_need == Some(*need) {
                diagnostics.push(BodyDiagnostic {
                    code: EFFECT_CODE,
                    text: format_covariant(alloc, format_args!("effect check made no progress resolving dependency {need:?}")),
                    start: 0,
                    end: 0,
                    notes: Covariant::new(Vec::new(), alloc),
                });
                return;
            }
            last_need = Some(*need);
        }
        match outcome {
            EffectCheckOutcome::Clean => {
                let Some(index) = closure_roots.next() else { return };
                let Some((&inst, &row)) = closure_rows.get_index(index) else {
                    diagnostics.push(BodyDiagnostic {
                        code: EFFECT_CODE,
                        text: Covariant::new(String::from_str("missing closure contract"), alloc),
                        start: 0,
                        end: 0,
                        notes: Covariant::new(Vec::new(), alloc),
                    });
                    return;
                };
                root_inst = inst;
                root_row = row;
                last_need = None;
            }
            EffectCheckOutcome::Malformed(err) => {
                let mut at = blaze_surface::Range::new(0, 0);
                let text = if err == blaze_effects::MarkError::CapabilityEffectInRow {
                    let span = r.store.fns.get(&body.owner)
                        .map(|head| super::heads::capability_effect_span(r.names, head)).transpose();
                    match span {
                        Ok(range) => {
                            if let Some(site) = range.flatten() {
                                at = site;
                            }
                            Covariant::new(String::from_str(CAPABILITY_IN_ROW), alloc)
                        }
                        Err(error) => format_covariant(alloc, format_args!("{CAPABILITY_IN_ROW} (signature error: {error:?})")),
                    }
                } else {
                    format_covariant(alloc, format_args!("malformed effect attribute: {err}"))
                };
                diagnostics.push(BodyDiagnostic {
                    code: EFFECT_CODE,
                    text,
                    start: at.start,
                    end: at.end,
                    notes: Covariant::new(Vec::new(), alloc),
                });
                return;
            }
            EffectCheckOutcome::Violations(findings) => {
                for f in findings.into_items() {
                    if let Some(steps) = f.chain {
                        witnesses.push(EffectWitness { word: f.word, steps });
                    }
                    diagnostics.push(BodyDiagnostic {
                        code: EFFECT_CODE,
                        text: f.message,
                        start: f.span.lo,
                        end: f.span.hi,
                        notes: Covariant::new(Vec::new(), alloc),
                    });
                }
                return;
            }
            EffectCheckOutcome::Error(err) => {
                diagnostics.push(BodyDiagnostic {
                    code: EFFECT_CODE,
                    text: format_covariant(alloc, format_args!("effect check error: {err}")),
                    start: 0,
                    end: 0,
                    notes: Covariant::new(Vec::new(), alloc),
                });
                return;
            }
            EffectCheckOutcome::Need(EffectNeed::Head(key)) => {
                let failed = ensure_effect_item(r, key).is_err();
                if failed || r.store.fns.get(&key).is_none() {
                    with alloc = alloc { failed_heads.insert(key); }
                }
            }
            EffectCheckOutcome::Need(EffectNeed::Adt(adt)) => {
                let failed = ensure_effect_item(r, adt).is_err();
                if failed || r.store.adts.get(&adt).is_none() {
                    with alloc = alloc { failed_adts.insert(adt); }
                }
            }
            EffectCheckOutcome::Need(EffectNeed::Static(key)) => {
                let failed = ensure_effect_item(r, key).is_err();
                if failed || r.store.statics.get(&key).is_none() {
                    with alloc = alloc { failed_statics.insert(key); }
                }
            }
            EffectCheckOutcome::Need(EffectNeed::ResolveCall { caller, callee, args, is_method }) => {
                let caller_air = cached_bodies.get().0.get(&caller.unspecialized());
                let Some(entry) = with_effect_scratch(r, diagnostics, alloc, |r, scratch| {
                    let mut subst = Covariant::new(Vec::new(), scratch);
                    if let Some(caller_args) = caller.type_args() {
                        if let Ok(slice) = r.store.tys.view().list(caller_args) {
                            with alloc = scratch { subst.extend_from_slice(slice); }
                        }
                    }
                    let caller_tys = caller_air?.ground.view();
                    let raw = caller_tys.list(args).ok()?;
                    let store_alloc = r.store.tys.alloc();
                    let mut copied = Covariant::new(with alloc = scratch { Vec::with_capacity(raw.len()) }, scratch);
                    for &ty in raw {
                        let ty = super::drop_with::copy_ty_into_portable(
                            caller_tys, ty, &subst, &mut r.store.tys, store_alloc, 0,
                        )?;
                        with alloc = scratch { copied.push(ty); }
                    }
                    Some(resolve_effect_call(r, crates, callee, &copied, &mut inst_args_cache, &mut inst_counts, alloc, scratch))
                }) else {
                    return;
                };
                let Some(entry) = entry else {
                    diagnostics.push(BodyDiagnostic {
                        code: EFFECT_CODE,
                        text: Covariant::new(String::from_str("effect check could not read AIR call type arguments"), alloc),
                        start: 0,
                        end: 0,
                        notes: Covariant::new(Vec::new(), alloc),
                    });
                    return;
                };
                with alloc = alloc { resolved_calls.insert(ResolvedCallKey { caller, callee, args, is_method }, entry); }
            }
            EffectCheckOutcome::Need(EffectNeed::ConstItem(key)) => {
                let val = if let Some((consts, const_prep)) = r.consts.take() {
                    let got = consts.value(r, const_prep, key).ok().and_then(super::consts::int_of);
                    r.consts = Some((consts, const_prep));
                    got
                } else {
                    None
                };
                with alloc = alloc { const_scalars.insert(key, val); }
            }
            EffectCheckOutcome::Need(EffectNeed::ResolveStoreCall { callee, args }) => {
                let Some(entry) = with_effect_scratch(r, diagnostics, alloc, |r, scratch| {
                    let mut copied_args = Covariant::new(Vec::new(), scratch);
                    if let Ok(slice) = r.store.tys.view().list(args) {
                        with alloc = scratch { copied_args.extend_from_slice(slice); }
                    }
                    resolve_effect_call(r, crates, callee, &copied_args, &mut inst_args_cache, &mut inst_counts, alloc, scratch)
                }) else {
                    return;
                };
                with alloc = alloc { resolved_store_calls.insert((callee, args), entry); }
            }
            EffectCheckOutcome::Need(EffectNeed::Body(inst)) => {
                let body_key = inst.unspecialized();
                if body_key == owner_inst {
                    match lower_effect_ir(r, body, done, None, alloc) {
                        Ok(ir) => { cached_bodies.insert(body_key, ir); }
                        Err(EffectLowerError::Binding(err)) => {
                            diagnostics.push(BodyDiagnostic {
                                code: EFFECT_CODE,
                                text: format_covariant(alloc, format_args!("effect argument binding failed: {err}")),
                                start: 0,
                                end: 0,
                                notes: Covariant::new(Vec::new(), alloc),
                            });
                            return;
                        }
                        Err(EffectLowerError::Lower(err)) => {
                            diagnostics.push(BodyDiagnostic {
                                code: EFFECT_CODE,
                                text: format_covariant(alloc, format_args!("effect check could not lower body ({err})")),
                                start: 0,
                                end: 0,
                                notes: Covariant::new(Vec::new(), alloc),
                            });
                            return;
                        }
                        Err(EffectLowerError::TypeTable(err)) => {
                            diagnostics.push(BodyDiagnostic {
                                code: EFFECT_CODE,
                                text: format_covariant(alloc, format_args!("effect check could not read body type table: {err}")),
                                start: 0,
                                end: 0,
                                notes: Covariant::new(Vec::new(), alloc),
                            });
                            return;
                        }
                        Err(EffectLowerError::Frame(err)) => {
                            effect_scratch_error(diagnostics, err, alloc);
                            return;
                        }
                    }
                    continue;
                }
                if let (true, EffectInst::Closure { ordinal, .. }) = (body_key.owner_key() == body.owner, body_key) {
                    let closure_expr = usize::try_from(ordinal).ok().and_then(|i| done.closures.column::<0>().get(i)).copied();
                    match closure_expr.map(|expr| lower_effect_ir(r, body, done, Some(expr), alloc)) {
                        Some(Ok(ir)) => {
                            with alloc = alloc { cached_bodies.insert(body_key, ir); }
                        }
                        Some(Err(EffectLowerError::Binding(err))) => {
                            diagnostics.push(BodyDiagnostic {
                                code: EFFECT_CODE,
                                text: format_covariant(alloc, format_args!("effect argument binding failed: {err}")),
                                start: 0,
                                end: 0,
                                notes: Covariant::new(Vec::new(), alloc),
                            });
                            return;
                        }
                        Some(Err(EffectLowerError::Lower(err))) => {
                            diagnostics.push(BodyDiagnostic {
                                code: EFFECT_CODE,
                                text: format_covariant(alloc, format_args!("effect check could not lower closure ({err})")),
                                start: 0,
                                end: 0,
                                notes: Covariant::new(Vec::new(), alloc),
                            });
                            return;
                        }
                        Some(Err(EffectLowerError::TypeTable(err))) => {
                            diagnostics.push(BodyDiagnostic {
                                code: EFFECT_CODE,
                                text: format_covariant(alloc, format_args!("effect check could not read closure type table: {err}")),
                                start: 0,
                                end: 0,
                                notes: Covariant::new(Vec::new(), alloc),
                            });
                            return;
                        }
                        Some(Err(EffectLowerError::Frame(err))) => {
                            effect_scratch_error(diagnostics, err, alloc);
                            return;
                        }
                        None => {
                            diagnostics.push(BodyDiagnostic {
                                code: EFFECT_CODE,
                                text: Covariant::new(String::from_str("effect check closure body unavailable or failed verification"), alloc),
                                start: 0,
                                end: 0,
                                notes: Covariant::new(Vec::new(), alloc),
                            });
                            return;
                        }
                    }
                    continue;
                }
                let owner_key = body_key.owner_key();
                let head = ensure_effect_item(r, owner_key);
                let target = if let Some(lib) = r.keys.library_in(r.names, owner_key) {
                    Some(LowerTarget::Free(lib))
                } else if r.keys.origin(owner_key).is_some() {
                    Some(LowerTarget::Member(owner_key))
                } else {
                    None
                };
                let materialized: Result<EffectAir<'a>, EffectBodyRefusal> = match (head, target) {
                    (Err(why), _) => Err(why),
                    (Ok(()), None) => Err(EffectBodyRefusal::Unavailable("no lowering target for callee owner")),
                    (Ok(()), Some(t)) => (|| {
                        let mut callee_body = lower_made(r, prepared, t).map_err(EffectBodyRefusal::Body)?;
                        if !callee_body.typeck.inline_fors.is_empty() {
                            super::inline_for::expand_concrete_body(r, prepared, &mut callee_body)
                                .map_err(EffectBodyRefusal::Check)?;
                        }
                        let spell = Spelling::of_body(&callee_body).map_err(EffectBodyRefusal::Spell)?;
                        let scope = callee_body.scope(&spell);
                        let callee_done = super::check::check_body(r, &callee_body, &scope).map_err(EffectBodyRefusal::Check)?;
                        if !callee_done.diags.is_empty() {
                            return Err(EffectBodyRefusal::Unavailable("callee typeck produced diagnostics"));
                        }
                        collect_closure_rows(r.names, &callee_body, &callee_done, &mut closure_rows)
                            .map_err(EffectBodyRefusal::Spell)?;
                        let closure_expr = match body_key {
                            EffectInst::Item { .. } => None,
                            EffectInst::Closure { ordinal, .. } => {
                                Some(*usize::try_from(ordinal).ok().and_then(|i| callee_done.closures.column::<0>().get(i)).ok_or(EffectBodyRefusal::Unavailable("closure ordinal out of range"))?)
                            }
                        };
                        let ir = lower_effect_ir(r, &callee_body, &callee_done, closure_expr, alloc)
                            .map_err(EffectBodyRefusal::Lower)?;
                        // Pre-lower and cache every closure of this callee owner in the same pass
                        // so `EffectInst::Closure` requests never need to re-lower or re-check the
                        // owner body a second time.
                        if matches!(body_key, EffectInst::Item { .. }) {
                            for (ord, &expr) in callee_done.closures.column::<0>().iter().enumerate() {
                                if let Ok(ord_u32) = u32::try_from(ord) {
                                    let closure_key = EffectInst::closure(owner_key, ord_u32);
                                    if !cached_bodies.contains_key(&closure_key) {
                                        if let Ok(cir) = lower_effect_ir(r, &callee_body, &callee_done, Some(expr), alloc) {
                                            with alloc = alloc { cached_bodies.insert(closure_key, cir); }
                                        }
                                    }
                                }
                            }
                        }
                        Ok(ir)
                    })(),
                };
                match materialized {
                    Ok(entry) => {
                        with alloc = alloc { cached_bodies.insert(body_key, entry); }
                    }
                    Err(why) => {
                        if matches!(body_key, EffectInst::Closure { .. }) {
                            diagnostics.push(BodyDiagnostic {
                                code: EFFECT_CODE,
                                text: format_covariant(alloc, format_args!("effect check could not materialize callee closure body ({why})")),
                                start: 0,
                                end: 0,
                                notes: Covariant::new(Vec::new(), alloc),
                            });
                            return;
                        }
                        with alloc = alloc { failed_bodies.insert(body_key, why); }
                    }
                }
            }
            EffectCheckOutcome::Need(EffectNeed::DropGlue(_)) => {
                diagnostics.push(BodyDiagnostic {
                    code: EFFECT_CODE,
                    text: Covariant::new(String::from_str("effect check requested unresolved drop glue"), alloc),
                    start: 0,
                    end: 0,
                    notes: Covariant::new(Vec::new(), alloc),
                });
                return;
            }
        }
    }
    diagnostics.push(BodyDiagnostic {
        code: EFFECT_CODE,
        text: Covariant::new(String::from_str("effect check exceeded round limit while resolving dependencies"), alloc),
        start: 0,
        end: 0,
        notes: Covariant::new(Vec::new(), alloc),
    });
}

#[cfg(test)]
#[test]
fn allocator_shims_require_a_lang_crate() {
    let item = |byte: u8| blaze_id::ItemKey(blaze_id::ContentId([byte; 32]));
    let crates = EffectCrates {
        core: Some(item(1).crate_prefix()),
        alloc: Some(item(2).crate_prefix()),
        std: Some(item(3).crate_prefix()),
    };
    for (name, caps, intrinsic) in [
        ("__rust_no_alloc_shim_is_unstable_v2", CapSet::NONE, EffectSet::PURE),
        ("__rust_alloc", CapSet::ALLOC, EffectSet::PURE),
        ("__rust_alloc_zeroed", CapSet::ALLOC, EffectSet::PURE),
        ("__rust_dealloc", CapSet::ALLOC, EffectSet::PURE),
        ("__rust_realloc", CapSet::ALLOC, EffectSet::PURE),
        ("__rust_alloc_error_handler", CapSet::NONE, EffectSet::PANIC),
    ] {
        assert!(crates.allocator_shim(item(4), name).is_none());
        for lib in [item(1), item(2), item(3)] {
            assert!(crates.allocator_shim(lib, name) == Some((caps, intrinsic)), "{name}");
        }
    }
    assert!(crates.allocator_shim(item(2), "__rust_other").is_none());
}

#[cfg(test)]
mod static_cell_tests {
    use super::{StaticSubstEnv, ty_has_unsafe_cell_in};
    use blaze_own::Alloc;
    use blaze_typeck::{ItemKey, PNode, PortableTys, RecordSchema, UintTy};

    #[test]
    fn nested_generic_statics_preserve_unsafe_cell_through_outer_env() {
        let mut tys = PortableTys::new_in(Alloc::global());
        let cell_key = ItemKey(0x1001);
        let atomic_key = ItemKey(0x1002);
        let inner_key = ItemKey(0x1003);
        let outer_key = ItemKey(0x1004);

        let u8_ty = crate::must_ok(tys.intern(PNode::Uint(UintTy::U8)), "u8");
        let p0 = crate::must_ok(tys.intern(PNode::Param(0)), "Param(0)");

        let cell_u8_args = crate::must_ok(tys.intern_list(&[u8_ty]), "cell args");
        let cell_u8 = crate::must_ok(tys.intern(PNode::Adt(cell_key, cell_u8_args)), "UnsafeCell<u8>");

        let empty = crate::must_ok(tys.intern_list(&[]), "empty");
        let atomic = crate::must_ok(tys.intern(PNode::Adt(atomic_key, empty)), "AtomicUsize");

        let inner_p0_args = crate::must_ok(tys.intern_list(&[p0]), "inner<T> args");
        let inner_p0 = crate::must_ok(tys.intern(PNode::Adt(inner_key, inner_p0_args)), "Inner<T>");

        let outer_atomic_args = crate::must_ok(tys.intern_list(&[atomic]), "outer<Atomic> args");
        let outer_atomic = crate::must_ok(tys.intern(PNode::Adt(outer_key, outer_atomic_args)), "Outer<Atomic>");

        let outer_u8_args = crate::must_ok(tys.intern_list(&[u8_ty]), "outer<u8> args");
        let outer_u8 = crate::must_ok(tys.intern(PNode::Adt(outer_key, outer_u8_args)), "Outer<u8>");

        let rec_fields = crate::must_ok(tys.intern_list(&[u8_ty, outer_atomic]), "record fields");
        let rec_with_cell = crate::must_ok(tys.intern(PNode::Record(RecordSchema(1), rec_fields)), "record");
        let union_fields = crate::must_ok(tys.intern_list(&[u8_ty, outer_atomic]), "union fields");
        let union_with_cell = crate::must_ok(tys.intern(PNode::Union(union_fields)), "union");
        let frozen_rec_fields = crate::must_ok(tys.intern_list(&[u8_ty, outer_u8]), "frozen rec fields");
        let frozen_rec = crate::must_ok(tys.intern(PNode::Record(RecordSchema(2), frozen_rec_fields)), "frozen rec");

        let mut deep_u8 = u8_ty;
        let mut deep_atomic = atomic;
        for _ in 0..4 {
            let args_u8 = crate::must_ok(tys.intern_list(&[deep_u8]), "deep u8 args");
            deep_u8 = crate::must_ok(tys.intern(PNode::Adt(outer_key, args_u8)), "deep outer u8");
            let args_at = crate::must_ok(tys.intern_list(&[deep_atomic]), "deep atomic args");
            deep_atomic = crate::must_ok(tys.intern(PNode::Adt(outer_key, args_at)), "deep outer atomic");
        }

        let fields = |adt: ItemKey, check: &mut dyn FnMut(blaze_typeck::PTy) -> bool| -> Option<bool> {
            if adt == atomic_key {
                Some(check(cell_u8))
            } else if adt == inner_key {
                Some(check(p0))
            } else if adt == outer_key {
                Some(check(inner_p0))
            } else {
                None
            }
        };

        let view = tys.view();
        assert!(ty_has_unsafe_cell_in(view, Some(cell_key), &fields, atomic, &StaticSubstEnv::Empty, 0));
        assert!(ty_has_unsafe_cell_in(view, Some(cell_key), &fields, outer_atomic, &StaticSubstEnv::Empty, 0));
        assert!(ty_has_unsafe_cell_in(view, Some(cell_key), &fields, deep_atomic, &StaticSubstEnv::Empty, 0));
        assert!(ty_has_unsafe_cell_in(view, Some(cell_key), &fields, rec_with_cell, &StaticSubstEnv::Empty, 0));
        assert!(ty_has_unsafe_cell_in(view, Some(cell_key), &fields, union_with_cell, &StaticSubstEnv::Empty, 0));
        assert!(!ty_has_unsafe_cell_in(view, Some(cell_key), &fields, outer_u8, &StaticSubstEnv::Empty, 0));
        assert!(!ty_has_unsafe_cell_in(view, Some(cell_key), &fields, deep_u8, &StaticSubstEnv::Empty, 0));
        assert!(!ty_has_unsafe_cell_in(view, Some(cell_key), &fields, frozen_rec, &StaticSubstEnv::Empty, 0));
    }
}


