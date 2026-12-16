//! Drive macro expansion as the cells resolve each call, then write the module scopes.

use blaze_hash::HashMap;
use blaze_id::ItemKey;
use crate::guarded::{Guarded, GuardedVec, guard};
use blaze_own::{Alloc, Bump};
use blaze_own::cap::Vec;

use blaze_surface::{ScopeBuilder, ScopeView};

use super::{BuiltDeps, CellError, Cells, EnumNames, FragId, MemberRefusal, Members};
use crate::Def;
use crate::facts::ScopeFacts;
use crate::resolve::Built;
use crate::scope::Resolved;
use crate::task::NamesPart;

/// The most rounds of made modules (blocks and expansions' modules found after a run) one
/// crate's solve takes: a crate past it is refused by name, never cut short.
pub const MOST_ROUNDS: u32 = 64;

/// Why the cell core wrote no scopes for a crate, naming the thing.
#[derive(Clone, Debug)]
pub enum Unwritten {
    TextualLimit { module: ItemKey },
    Load(CellError),
    Run(CellError),
    /// A module with `count` imports or calls the core holds as outside what it follows, or
    /// left undecided: its scope would not be the answer (rule 3: refused, never guessed).
    Unknown { module: ItemKey, count: u32, why: &'static str },
    /// Made modules kept appearing past [`MOST_ROUNDS`] rounds.
    Rounds,
    /// D116's equality check (asked by the driver's [`crate::task::Par::decide_check`]) stopped.
    Decide(super::DecideError),
    /// The crate's groups were not found (groups.rs).
    Groups(super::GroupsError),
    /// A one-group solve could not solve its members alone (edit.rs sorts the reason: a
    /// construct not solved incrementally yet, or a failure; it never solves whole itself).
    Member(super::MemberRefusal),
}

impl core::fmt::Display for Unwritten {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Unwritten::TextualLimit { module } => write!(f, "module {module:?}: textual cut exceeds the record limit"),
            Unwritten::Load(e) => write!(f, "the cell core's load: {e}"),
            Unwritten::Run(e) => write!(f, "the cell core's run: {e}"),
            Unwritten::Unknown { module, count, why } => {
                write!(f, "module {module:?}: {count} imports or macro calls the cell core does not follow or left undecided ({why})")
            }
            Unwritten::Rounds => write!(f, "made modules kept appearing past {MOST_ROUNDS} rounds of the cell core"),
            Unwritten::Decide(e) => write!(f, "{e}"),
            Unwritten::Groups(e) => write!(f, "{e}"),
            Unwritten::Member(r) => write!(f, "the one-group solve is refused: {r:?}"),
        }
    }
}

/// What [`solve_and_write`] gives: every module's scope, and the extern prelude's names the
/// crate's macro-written root `extern crate` items added (R8; the Reference,
/// `names.preludes.extern.decl`: an `extern crate` at the root adds its name to the extern
/// prelude), sorted by name: none of them is a name the prelude had before.
pub(crate) struct Solved<'a> {
    pub done: HashMap<ItemKey, Resolved<'a, &'a str>, Alloc<'a>>,
    pub added_externs: GuardedVec<'a, (&'a str, ItemKey)>,
    /// Final `#[macro_use]` prelude in canonical expanded source order, when a macro-expanded
    /// crate-root `#[macro_use] extern crate` modified it.
    pub final_macro_use: Option<Vec<blaze_surface::MacroUseCrate<&'a str>>>,
    /// D116's equality check of this crate, when the driver asked for it.
    pub decide: Option<super::DecideCheck<'a, &'a str>>,
    /// The crate's groups as the solve found them (groups.rs), written into records from the
    /// final scopes by the caller.
    pub groups: GuardedVec<'a, super::GroupShape<'a>>,
    /// D189 step 4: for each body place the caller held (`BodySrc::place`: the fragment's
    /// owner and the place in it), the length of its module's textual sequence there
    /// ([`Cells::textual_cuts`]), sorted by place; a place not read here is left out.
    pub cuts: GuardedVec<'a, ((ItemKey, u32), u32)>,
    /// Sorted, deduplicated foreign crate prefixes (`[u8; 8]`) semantically resolved during this
    /// crate's name resolution and macro expansion (`extern crate` incl. `as _`, `use` incl.
    /// `as _`, globs, `#[macro_use]`, and macro/derive/attribute calls).
    pub used_dep_prefixes: GuardedVec<'a, [u8; 8]>,
}

/// Solves the crate under `root` with the cell core and writes each of its modules' scopes.
/// `expand_batch(batch)` expands a deterministic wave of resolved calls in ascending `ItemId`
/// order. [`ScopeFacts::with_expansion`] lends each expansion to the solver. `made` appends
/// new modules from expansions and blocks. `places` says where a block's body is written. `held` lists the
/// places of the bodies whose blocks are left to their own solve (D189 step 4,
/// `BlockScopes::Bodies`), each counted into [`Solved::cuts`]. When `par_workers > 1` and
/// `par_alloc` is `Some` (a thread-safe allocator living for `'a`), `NamesPart::Scopes` builds
/// module scopes in parallel via `par.map` and merges them in exact sorted `ItemKey` order.
#[expect(clippy::too_many_arguments, reason = "the solve's inputs, each named; one caller")]
pub(crate) fn solve_and_write<'a, F: ScopeFacts<Name = &'a str>, P: crate::task::Par>(
    facts: &F,
    built: &Built<'_, 'a>,
    enums: &dyn EnumNames<&'a str>,
    places: &dyn Fn(ItemKey) -> Option<(ItemKey, u32)>,
    root: ItemKey,
    expand_batch: &dyn Fn(&[(ItemKey, Def)]),
    made: &dyn Fn(&mut GuardedVec<'_, ItemKey>),
    held: &dyn Fn(&mut GuardedVec<'_, (ItemKey, u32)>),
    check: Option<&dyn Fn() -> u64>,
    plant: crate::task::DecidePlant,
    groups: bool,
    only: Option<Members<'_>>,
    part: &dyn Fn(NamesPart),
    solve_scratch: &dyn Fn(&mut dyn FnMut(Alloc<'_>)) -> crate::task::Scratch,
    par: &P,
    par_alloc: Option<Alloc<'a>>,
    par_workers: usize,
    bump: Bump<'a>,
) -> Result<Solved<'a>, Unwritten> {
    let out_alloc = bump.alloc();
    let solve_in = |solver_alloc: Alloc<'_>| -> Result<Solved<'a>, Unwritten> {
        let deps = BuiltDeps { built, alloc: out_alloc, asks: true, through: core::cell::Cell::new(None) };
        // A one-group solve reads its members' texts alone (edit.rs).
        let read = |k: ItemKey| only.is_none_or(|o| o.holds(k));
        // Every other module of the crate from its group's record when a member first reads it,
        // its scope kept to be written as it was.
        let records = only.map(|o| OutsideRecords { o, alloc: bump, recorded: core::cell::RefCell::new(GuardedVec::new_in(out_alloc)) });
        part(NamesPart::Load);
        let mut c = Cells::load_reading(facts, root, Some(&deps), super::CellPlant::None, &read, solver_alloc).map_err(Unwritten::Load)?;
        // A driver's control of its oracle (task/fill.rs `Par::decide_plant`): the plant is read by
        // the on-demand walk alone (decide.rs), so the whole solve below is unchanged by it.
        if check.is_some() && plant == crate::task::DecidePlant::CachesOpenCycle {
            c.plant = super::CellPlant::DecideCachesOpenCycle;
        }
        c.enums = Some(enums);
        // The root's scope gathers every module's expanded `#[macro_export]`s (task/exports.rs
        // `publish_expanded_exports` reads every scope): a group holding the root reads every
        // module's record, the rest only those its members read.
        let every = only.is_some_and(|o| o.holds(root));
        if let (Some(r), Some(_)) = (&records, only) {
            if check.is_some() {
                return Err(Unwritten::Member(MemberRefusal::DecideCheck));
            }
            c.outside = Some(r);
            part(NamesPart::Outside);
            c.pend(0..c.modules.len() as super::ModId);
            c.fill_macro_use_children();
            if every {
                for m in 0..c.modules.len() as super::ModId {
                    c.fill_pending(m);
                }
            }
        }
        part(NamesPart::Run);
        c.run_batched(facts, expand_batch, &[]).map_err(Unwritten::Run)?;
        // The modules no `mod` line names (a block's module) and those made after the walk: solved
        // after the rest, round by round, until a run makes none.
        let mut rounds = 0u32;
        let mut discovered = GuardedVec::new_in(solver_alloc);
        loop {
            let seen = discovered.len();
            made(&mut discovered);
            let extra = c.unloaded(&mut discovered[seen..]);
            if extra.is_empty() {
                break;
            }
            rounds += 1;
            if rounds > MOST_ROUNDS {
                return Err(Unwritten::Rounds);
            }
            // A made module outside the members (a block of a body outside, a module an expansion
            // outside wrote) is answered from its group's record, as a walked one is.
            part(NamesPart::Load);
            let (_, outside) = c.load_more_reading(facts, extra, places, &read).map_err(Unwritten::Load)?;
            if only.is_some() {
                part(NamesPart::Outside);
                c.pend(outside.iter().copied());
                c.fill_macro_use_children();
                if every {
                    for &m in outside.iter() {
                        c.fill_pending(m);
                    }
                }
            }
            part(NamesPart::Run);
            c.run_batched(facts, expand_batch, &[]).map_err(Unwritten::Run)?;
        }
        // Each held body's cut of its module's textual sequence, over the final fragments.
        let mut at: GuardedVec<'_, (ItemKey, u32)> = GuardedVec::new_in(solver_alloc);
        held(&mut at);
        at.sort_unstable();
        at.dedup();
        let mut cuts: GuardedVec<'a, ((ItemKey, u32), u32)> = GuardedVec::with_capacity_in(at.len(), out_alloc);
        c.textual_cuts(&at, &mut cuts).map_err(|module| Unwritten::TextualLimit { module })?;
        part(NamesPart::Scopes);
        // A member that read a module the solve holds neither the text nor a record of saw it as
        // unknown: the refusal names the cause, before any scope's unknowns (E13's on-demand
        // driver, cells/lazy.rs, solves that module first and asks again).
        if let Some(r) = c.member_refusal {
            return Err(Unwritten::Member(r));
        }
        let ix = c.write_index(solver_alloc).map_err(|module| Unwritten::TextualLimit { module })?;
        let mut keys: GuardedVec<'_, ItemKey> = GuardedVec::with_capacity_in(c.modules.len(), solver_alloc);
        keys.extend(c.modules.iter().filter(|m| !m.foreign && !m.unread && m.text != FragId::MAX).map(|m| m.key));
        keys.sort_unstable();
        let extra_recorded = records.as_ref().map_or(0, |r| r.recorded.borrow().len());
        let mut done: HashMap<ItemKey, Resolved<'a, &'a str>, Alloc<'a>> = HashMap::with_capacity_in(keys.len() + extra_recorded, out_alloc);
        if let Some(shared_alloc) = par_alloc.filter(|_| par_workers > 1 && keys.len() >= 16) {
            // `&Cells` and `&WriteIndex` are read-only during `Cells::scope`; swapping `c.alloc`
            // temporarily to the thread-safe `shared_alloc` ensures the ephemeral `seen`/`stack`
            // scratch inside `scope()` never touches the single-threaded `solver_alloc` frame.
            let saved_alloc = core::mem::replace(&mut c.alloc, shared_alloc);
            let mut built_scopes: GuardedVec<'_, Option<(ItemKey, Guarded<'a, ScopeBuilder<&'a str>>, u32)>> =
                GuardedVec::with_capacity_in(keys.len(), solver_alloc);
            par.map(
                keys.len(),
                |idx| {
                    let k = keys.get(idx).copied()?;
                    let (scope, unknown) = with alloc = shared_alloc { c.scope(&ix, k) }?;
                    Some((k, scope, unknown))
                },
                &mut built_scopes,
            );
            c.alloc = saved_alloc;
            for entry in built_scopes {
                let Some((k, scope, unknown)) = entry else { continue };
                if unknown > 0 {
                    return Err(Unwritten::Unknown { module: k, count: unknown, why: c.first_unknown(&ix, k) });
                }
                done.insert(k, Resolved { scope });
            }
        } else {
            for &k in keys.iter() {
                let Some((scope, unknown)) = (with alloc = out_alloc { c.scope(&ix, k) }) else { continue };
                if unknown > 0 {
                    return Err(Unwritten::Unknown { module: k, count: unknown, why: c.first_unknown(&ix, k) });
                }
                done.insert(k, Resolved { scope });
            }
        }
        // The modules outside the group a member read: their scopes as their records hold them.
        if let Some(r) = &records {
            for (k, view) in r.recorded.borrow().iter() {
                let scope = with alloc = out_alloc { guard(ScopeBuilder::from(view), out_alloc) };
                done.insert(*k, Resolved { scope });
            }
        }
        let mut added_externs: GuardedVec<'a, (&'a str, ItemKey)> = GuardedVec::with_capacity_in(c.outer.added.len(), out_alloc);
        added_externs.extend(c.outer.added.iter().map(|(&name, &root)| (name, root)));
        // D116: every cell decided again on demand over the frozen tables, after the scopes are
        // written (it leaves `c` re-decided; nothing reads `c` after it).
        // D116 point 7: the records at module grain against the written scopes, before `decide`
        // re-decides `c`.
        let links = check.map(|_| c.links_agree(solver_alloc, out_alloc));
        let decide = match check {
            Some(now) => {
                let mut d = super::decide::check(&mut c, now, out_alloc).map_err(Unwritten::Decide)?;
                d.links = links;
                Some(d)
            }
            None => None,
        };
        // E4: the groups, over the decided values (after D116's check, which re-decides `c`;
        // `groups` leaves every value as it found it), when the caller asked.
        // A member's own text: its own fragment's `ModuleDecls` record, as the facts hold it.
        let own = |k: ItemKey| -> Result<blaze_id::ContentId, super::GroupsError> {
            let fail = |error| super::GroupsError::Own { module: k, error };
            let info = facts.module(k).map_err(|e| fail(super::OwnError::Facts(e)))?;
            let bytes = facts.with_decls(k, |decls| decls.write(k, &info, solver_alloc))
                .map_err(|e| fail(super::OwnError::Facts(e)))?
                .map_err(|e| fail(super::OwnError::Write(e)))?;
            Ok(super::groups::own_digest(&bytes))
        };
        // A one-group solve writes its members' groups alone.
        part(NamesPart::Groups);
        let groups = if groups { c.groups(&|k| read(k) && done.contains_key(&k), &own, &done, out_alloc).map_err(Unwritten::Groups)? } else { GuardedVec::new_in(out_alloc) };
        let used_dep_prefixes = c.used_dep_prefixes(out_alloc);
        if let Some(r) = c.member_refusal {
            return Err(Unwritten::Member(r));
        }
        let final_macro_use = c.outer.macro_use_changed.then(|| with alloc = out_alloc {
            let mut list = Vec::<blaze_surface::MacroUseCrate<&'a str>>::with_capacity(c.macro_use.len());
            for slot in c.macro_use.iter() {
                let only = slot.only.as_ref().map(|names| Vec::from_slice(names));
                list.push(blaze_surface::MacroUseCrate { root: slot.root, only });
            }
            list
        });
        Ok(Solved { done, added_externs, final_macro_use, decide, groups, cuts, used_dep_prefixes })
    };
    // The result owns output buffers, even when the solve uses scratch.
    let mut result = None;
    let mode = solve_scratch(&mut |solver_alloc| {
        if result.is_none() {
            result = Some(solve_in(solver_alloc));
        }
    });
    match (mode, result) {
        (crate::task::Scratch::Reset, Some(res)) => res,
        (_, None | Some(Err(_))) => solve_in(out_alloc),
        (_, Some(Ok(Solved { final_macro_use: None, .. }))) => solve_in(out_alloc),
        (_, Some(Ok(Solved { final_macro_use: Some(macro_use), .. }))) => {
            macro_use.drop_with_each(out_alloc, out_alloc);
            solve_in(out_alloc)
        }
    }
}

impl<N: crate::Name> Cells<'_, N> {
    /// Compact just this round's suffix. Keep the buffer length intact as the discovery
    /// cursor, even for keys already reached through a `mod` line or published twice.
    pub(super) fn unloaded<'k>(&self, fresh: &'k mut [ItemKey]) -> &'k [ItemKey] {
        let mut count = 0;
        for i in 0..fresh.len() {
            let key = fresh[i];
            if !self.by_key.contains_key(&key) {
                fresh[count] = key;
                count += 1;
            }
        }
        let keys = &mut fresh[..count];
        keys.sort_unstable();
        let mut unique = 0;
        for i in 0..keys.len() {
            if unique == 0 || keys[i] != keys[unique - 1] {
                keys[unique] = keys[i];
                unique += 1;
            }
        }
        &keys[..unique]
    }
}

/// A one-group solve's records of the modules outside its members ([`super::Outside`]): each
/// scope read in place from its group's record, copied aligned into `alloc` and kept in
/// `recorded` to be written as it was.
struct OutsideRecords<'r, 'a> {
    o: Members<'r>,
    alloc: Bump<'a>,
    recorded: core::cell::RefCell<GuardedVec<'a, (ItemKey, ScopeView<'a>)>>,
}

impl<'a> super::Outside<&'a str> for OutsideRecords<'_, 'a> {
    fn fill(&self, key: ItemKey, into: &mut super::Filled<'_, &'a str>) -> Result<Option<blaze_id::ContentId>, MemberRefusal> {
        let Some(g) = self.o.records.group_of(key) else { return Ok(None) };
        let scope = g.scope_of(key).map_err(|error| MemberRefusal::Record { module: key, error })?;
        let globs = g.globs_of(key).ok_or(MemberRefusal::NoGlobsCell { module: key })?;
        let view = ScopeView::read(crate::resolve::aligned(scope, self.alloc)).map_err(|_| MemberRefusal::Scope { module: key })?;
        into.macro_exports = view.macro_exports().next().is_some();
        into.bindings.extend(view.bindings());
        into.globs.extend(view.globs());
        into.textual = g.textual_of(key);
        if into.textual.is_some() {
            into.defs.extend(view.textual());
            into.marks.extend(view.marks());
        }
        self.recorded.borrow_mut().push((key, view));
        Ok(Some(globs))
    }
}
