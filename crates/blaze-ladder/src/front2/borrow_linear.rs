//! The linearity check's driver (linear.md, errors-must-be-handled.md phase 2): what the check
//! in blaze-flow-lower linear.rs asks, answered from the head records, and its findings filed
//! into the body's borrow verdict as `linear` and `must_handle` findings, so a finding refuses
//! the item exactly as a borrow error does.
//!
//! **Summaries.** Each ADT the body's types reach through owned positions (fields, variants,
//! tuple and array elements, `Box` contents; never through a reference or a pointer) is made
//! once ([`ensure_fact`](super::ensure_fact), as the drop summary makes the ADTs it reaches)
//! and summarised: its mark (`#[blaze::linear]`, `#[blaze::must_handle]`, `#[blaze::holds]`,
//! [`super::super::heads::LinearMarks`]), and what each field holds, as kinds held at every
//! instantiation and type arguments whose values it holds ([`Holds`]), a least fixed point
//! over recursive types. `ManuallyDrop`, `PhantomData` and unions hold nothing; `Box` holds its
//! argument; a struct's field holds no must-handle value (a move into a struct's field
//! consumes the error). One read row per ADT, `BorrowAdt` with [`LINEAR_DETAIL`], its answer
//! the summary's digest (rule 21).
//!
//! **Callees.** A callee is `Forgets` when it is `core::mem::forget`, `core::mem::drop`,
//! `ManuallyDrop::new` or `Box::leak`, `DiscardsError` when it is one of the methods of core's
//! inherent `Result` impls that drop the `Err` (errors-must-be-handled.md phase 1's list), and
//! `ErrorToClosure` for `unwrap_or_else` and `map_or_else`, which hand the `Err` to a callable
//! (a closure expression there has its body checked, linear.md rule 8; anything else is a
//! discard).
//!
//! **Not read.** An ADT whose head could not be made is no answer: the body is not checked
//! (`FactUnread`), except in a body none of whose made ADTs carries a mark, where it is taken as
//! unmarked (rule 4: a program with no mark builds as before; the hole is a mark hidden behind
//! an ADT the store cannot make).
//!
//! **Asked past the gathering.** The check asks only about ADTs in owned positions of the
//! body's types and of the gathered ADTs' fields (a row behind a reference, `*self` of
//! `self.field`, is not asked: linear.rs `Pass::is_struct`). One it asks about that was not
//! gathered is [`BorrowRefused::LinearUngathered`], by the ADT's path and where it was met.

use blaze_flow_lower::linear::{Callee, HOLDS_LINEAR, HOLDS_MUST_HANDLE, Holds, LinearAdt, LinearFacts, LinearFinding, LinearKind, LinearOutcome, Mark, NotChecked, check_linear};
use blaze_own::{AVec, Alloc};
use blaze_typeck as tc;
use blaze_typeck::StableHasher;

use super::super::item_shown::ItemShown;
use super::super::reads::{Fact, FactKind};
use super::{AdtUnmade, Body, BorrowDiagnostic, BorrowFacts, BorrowLangs, BorrowRefused, BorrowVerdict, FactUnread, NamesSource, Origin, Read, Records, Want, Words, checker_of};

/// The `detail` of an ADT's linearity summary read.
pub const LINEAR_DETAIL: u64 = 18;
const LINEAR_DOMAIN: &str = "blaze-ladder front2 borrow linear adt v1";

/// The most ADTs one body's summaries reach (rule 18).
const MOST_ADTS: usize = 4096;
/// The most type nodes one walk visits (rule 18).
const MOST_STEPS: usize = 1 << 16;
/// The most rounds of the summaries' fixed point (rule 18): each round adds a bit or stops.
const MOST_ROUNDS: usize = 512;

/// The methods of core's unmarked inherent `Result` impls that drop the `Err` when called on a
/// `Result` by value (errors-must-be-handled.md phase 1, linear.md rule 4's list).
const RESULT_DISCARDS: [&str; 6] = ["ok", "unwrap_or", "unwrap_or_default", "map_or", "or", "and"];
/// The methods of core's inherent `Result` impls that hand the `Err` to the callable in argument 1
/// (`Callee::ErrorToClosure`): a closure there has its body checked (linear.md rule 8), so the
/// error is its to handle; anything else there is taken as a discard.
const RESULT_TO_CLOSURE: [&str; 2] = ["unwrap_or_else", "map_or_else"];

struct Node {
    key: tc::ItemKey,
    adt: LinearAdt,
    /// Its variants in [`Summaries::variants`]; `None`: its head was not made.
    variants: Option<(u32, u32)>,
    inert: bool,
}

/// The answers the check reads, for one body.
struct Summaries<'a> {
    nodes: AVec<'a, Node>,
    /// `(key, node)`, sorted by key.
    index: AVec<'a, (tc::ItemKey, u32)>,
    /// Per variant, its fields in `fields`.
    variants: AVec<'a, (u32, u32)>,
    /// Per field, its type (in the store's table) and what it holds.
    fields: AVec<'a, (tc::PTy, Holds)>,
    callees: AVec<'a, (tc::ItemKey, Callee)>,
    consumes: bool,
}

impl Summaries<'_> {
    fn node(&self, k: tc::ItemKey) -> Option<&Node> {
        let i = self.index.binary_search_by_key(&k, |&(x, _)| x).ok()?;
        self.nodes.get(self.index[i].1 as usize)
    }

    fn variant(&self, k: tc::ItemKey, v: u32) -> Option<(u32, u32)> {
        let (start, n) = self.node(k)?.variants?;
        if v >= n {
            return None;
        }
        self.variants.get((start + v) as usize).copied()
    }
}

impl LinearFacts for Summaries<'_> {
    fn adt(&self, adt: tc::ItemKey) -> Option<LinearAdt> {
        let n = self.node(adt)?;
        n.variants.map(|_| n.adt)
    }

    fn field(&self, adt: tc::ItemKey, variant: u32, field: u32) -> Option<Holds> {
        let (start, n) = self.variant(adt, variant)?;
        if field >= n {
            return None;
        }
        self.fields.get((start + field) as usize).map(|&(_, h)| h)
    }

    fn field_count(&self, adt: tc::ItemKey, variant: u32) -> Option<u32> {
        self.variant(adt, variant).map(|(_, n)| n)
    }

    fn callee(&self, callee: tc::ItemKey) -> Callee {
        match self.callees.binary_search_by_key(&callee, |&(k, _)| k) {
            Ok(i) => self.callees[i].1,
            Err(_) => Callee::Plain,
        }
    }

    fn owner_consumes(&self) -> bool {
        self.consumes
    }
}

/// The ADT keys `t` names in owned positions, pushed onto `out` once each.
fn adts_in(tys: tc::PTys<'_>, t: tc::PTy, stack: &mut AVec<'_, tc::PTy>, out: &mut AVec<'_, tc::ItemKey>, steps: &mut usize) -> Result<(), ()> {
    stack.clear();
    stack.push(t);
    while let Some(t) = stack.pop() {
        *steps += 1;
        if *steps > MOST_STEPS {
            return Err(());
        }
        match tys.node(t) {
            Ok(tc::PNode::Adt(k, args)) => {
                if !out.contains(&k) {
                    out.push(k);
                }
                stack.extend_from_slice(tys.list(args).map_err(|_| ())?);
            }
            Ok(tc::PNode::Tuple(l) | tc::PNode::Record(_, l)) => stack.extend_from_slice(tys.list(l).map_err(|_| ())?),
            Ok(tc::PNode::Array(e, _) | tc::PNode::Slice(e) | tc::PNode::Pat(e, _)) => stack.push(e),
            Ok(_) => {}
            Err(_) => return Err(()),
        }
    }
    Ok(())
}

/// What `t` (a field's type, in the store's table) holds, under the summaries so far.
fn ty_holds(s: &Summaries<'_>, tys: tc::PTys<'_>, t: tc::PTy, depth: u32, unknown: &mut bool) -> Holds {
    if depth > 64 {
        *unknown = true;
        return Holds::default();
    }
    let mut h = Holds::default();
    match tys.node(t) {
        Ok(tc::PNode::Param(i)) if i < 64 => {
            h.args = 1u64 << i;
            h.args_m = 1u64 << i;
        }
        Ok(tc::PNode::Param(_)) => *unknown = true,
        Ok(tc::PNode::Adt(k, args)) => {
            let Some(n) = s.node(k) else {
                *unknown = true;
                return h;
            };
            let a = n.adt;
            h.fixed |= match a.mark {
                Mark::None => 0,
                Mark::Linear => HOLDS_LINEAR,
                Mark::MustHandle => HOLDS_MUST_HANDLE,
            } | a.holds.fixed;
            let args = tys.list(args).unwrap_or(&[]);
            for (j, &arg) in args.iter().enumerate().take(64) {
                let bit = 1u64 << j;
                if a.holds.args & bit == 0 {
                    continue;
                }
                let sub = ty_holds(s, tys, arg, depth + 1, unknown);
                h = h.union(if a.holds.args_m & bit != 0 { sub } else { sub.without_must_handle() });
            }
        }
        Ok(tc::PNode::Tuple(l) | tc::PNode::Record(_, l)) => {
            for &e in tys.list(l).unwrap_or(&[]) {
                h = h.union(ty_holds(s, tys, e, depth + 1, unknown));
            }
        }
        Ok(tc::PNode::Array(e, _) | tc::PNode::Slice(e) | tc::PNode::Pat(e, _)) => h = ty_holds(s, tys, e, depth + 1, unknown),
        Ok(_) => {}
        Err(_) => *unknown = true,
    }
    h
}

fn holds_digest(h: &mut StableHasher, x: Holds) {
    h.tag(x.fixed);
    h.u64(x.args);
    h.u64(x.args_m);
}

/// The summaries of every ADT the body reaches and its callees' kinds. `Err`: a fact not read
/// (the body is not checked). `Ok(None)`: the body names no marked type at all.
fn summaries<'n, 'a, S: NamesSource<'n>>(
    r: &mut Records<'_, 'n, S>,
    body: &Body<'n>,
    done: &tc::Checked<'_>,
    langs: BorrowLangs,
    reads: &mut AVec<'a, Read>,
    alloc: Alloc<'a>,
) -> Result<Option<Summaries<'a>>, FactUnread> {
    let mut keys: AVec<'a, tc::ItemKey> = AVec::new_in(alloc);
    let mut stack: AVec<'a, tc::PTy> = AVec::new_in(alloc);
    let mut steps = 0usize;
    let walk_bound = FactUnread::Bound { item: body.owner, what: "the linearity check's walk of the body's types", most: MOST_STEPS as u32 };
    {
        let tys = done.types.view();
        for &t in done.expr_ty.iter().chain(done.pat_ty.iter()) {
            adts_in(tys, t, &mut stack, &mut keys, &mut steps).map_err(|()| walk_bound)?;
        }
    }
    let mut s = Summaries {
        nodes: AVec::new_in(alloc),
        index: AVec::new_in(alloc),
        variants: AVec::new_in(alloc),
        fields: AVec::new_in(alloc),
        callees: AVec::new_in(alloc),
        consumes: false,
    };
    let mut unmade: Option<FactUnread> = None;
    let mut any_mark = false;
    let mut cursor = 0usize;
    while let Some(&key) = keys.get(cursor) {
        cursor += 1;
        if keys.len() > MOST_ADTS {
            return Err(FactUnread::Bound { item: body.owner, what: "the ADTs the linearity check reaches", most: MOST_ADTS as u32 });
        }
        if !r.store.adts.contains_key(&key) {
            let made = match r.keys.library_in(r.names, key) {
                Some(lib) => super::ensure_fact(r, key, Want::Adt(lib), "an ADT the linearity check reaches"),
                None => Err(FactUnread::Unmade { item: key, why: AdtUnmade::NoLibraryKey, what: "an ADT the linearity check reaches" }),
            };
            if let Err(why) = made {
                if unmade.is_none() {
                    unmade = Some(why);
                }
                s.nodes.push(Node { key, adt: unmarked(), variants: None, inert: true });
                continue;
            }
        }
        let Some(row) = r.store.adts.get(&key) else {
            if unmade.is_none() {
                unmade = Some(FactUnread::Unmade { item: key, why: AdtUnmade::NoRow, what: "an ADT the linearity check reaches" });
            }
            s.nodes.push(Node { key, adt: unmarked(), variants: None, inert: true });
            continue;
        };
        let marks = row.linear;
        let mark = if marks.linear() {
            Mark::Linear
        } else if marks.must_handle() {
            Mark::MustHandle
        } else {
            Mark::None
        };
        any_mark |= mark != Mark::None || marks.holds();
        let boxed = langs.owned_box == Some(key);
        let inert = row.kind == tc::AdtKind::Union || langs.manually_drop == Some(key) || langs.phantom_data == Some(key);
        let is_enum = row.kind == tc::AdtKind::Enum;
        let start = s.variants.len() as u32;
        let field_start = s.fields.len() as u32;
        for v in row.variants.iter() {
            let Some(fs) = row.fields.get(v.fields.range()) else {
                return Err(FactUnread::Malformed { item: key, what: "a variant's fields, past the ADT's field rows (the linearity summaries)" });
            };
            s.variants.push((s.fields.len() as u32, fs.len() as u32));
            for f in fs {
                s.fields.push((f.ty, Holds::default()));
            }
        }
        let variants = (start, row.variants.len() as u32);
        let holds = if boxed { Holds { fixed: 0, args: 1, args_m: 1 } } else { Holds::default() };
        let adt = LinearAdt { mark, holds, is_enum, variants: variants.1, boxed, holder: marks.holds() };
        s.nodes.push(Node { key, adt, variants: Some(variants), inert });
        if inert || boxed {
            // `Box`'s argument is reached through the body's own types; its fields are not.
            continue;
        }
        let tys = r.store.tys.view();
        for i in field_start..s.fields.len() as u32 {
            let t = s.fields[i as usize].0;
            adts_in(tys, t, &mut stack, &mut keys, &mut steps).map_err(|()| walk_bound)?;
        }
    }
    if !any_mark {
        // Read all the same: a mark added to any reached ADT changes its answer (rule 21).
        file_reads(&s, reads);
        return Ok(None);
    }
    if let Some(why) = unmade {
        return Err(why);
    }
    for (i, n) in s.nodes.iter().enumerate() {
        s.index.push((n.key, i as u32));
    }
    s.index.sort_unstable_by_key(|&(k, _)| k);
    // The least fixed point: every summary starts holding nothing, and each round adds what
    // its fields hold under the last round's summaries.
    let tys = r.store.tys.view();
    let mut unknown = false;
    let mut rounds = 0usize;
    loop {
        rounds += 1;
        if rounds > MOST_ROUNDS {
            return Err(FactUnread::Bound { item: body.owner, what: "the rounds of the linearity summaries' fixed point", most: MOST_ROUNDS as u32 });
        }
        let mut changed = false;
        for i in 0..s.nodes.len() {
            let n = &s.nodes[i];
            let Some((vs, vn)) = n.variants else { continue };
            if n.inert || n.adt.boxed {
                continue;
            }
            let is_struct = !n.adt.is_enum;
            let mut whole = if n.adt.holder { Holds::ALL_ARGS } else { Holds::default() };
            for v in vs..vs + vn {
                let (fs, fnn) = s.variants[v as usize];
                for f in fs..fs + fnn {
                    let t = s.fields[f as usize].0;
                    let mut h = ty_holds(&s, tys, t, 0, &mut unknown);
                    if is_struct {
                        h = h.without_must_handle();
                    }
                    let old = s.fields[f as usize].1;
                    let new = old.union(h);
                    if new != old {
                        s.fields[f as usize].1 = new;
                        changed = true;
                    }
                    whole = whole.union(new);
                }
            }
            let old = s.nodes[i].adt.holds;
            let new = old.union(whole);
            if new != old {
                s.nodes[i].adt.holds = new;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    if unknown {
        return Err(FactUnread::Bound { item: body.owner, what: "a field type the linearity summaries could not read (a parameter past 64, a node, or nesting past 64)", most: 64 });
    }
    file_reads(&s, reads);
    s.consumes = r.store.fns.get(&body.owner).is_some_and(|f| f.qualifiers.consumes());
    let ok_variant = r.index.lang("Ok").map(checker_of);
    for &k in done.callees.column::<1>().iter() {
        if s.callees.iter().any(|&(x, _)| x == k) {
            continue;
        }
        let c = callee_kind(r, langs, ok_variant, k)?;
        if c != Callee::Plain {
            s.callees.push((k, c));
        }
    }
    s.callees.sort_unstable_by_key(|&(k, _)| k);
    Ok(Some(s))
}

/// One `BorrowAdt` read per reached ADT, detail [`LINEAR_DETAIL`]: its summary's digest, or no
/// answer for an ADT whose head was not made.
fn file_reads(s: &Summaries<'_>, reads: &mut AVec<'_, Read>) {
    for n in s.nodes.iter() {
        let fact = Fact { kind: FactKind::BorrowAdt, key: n.key.0, detail: LINEAR_DETAIL };
        let Some((vs, vn)) = n.variants else {
            reads.push(Read { fact, answer: None });
            continue;
        };
        let mut h = StableHasher::new(LINEAR_DOMAIN);
        h.tag(n.adt.mark as u8);
        h.tag(u8::from(n.adt.boxed) | u8::from(n.adt.holder) << 1 | u8::from(n.inert) << 2 | u8::from(n.adt.is_enum) << 3);
        holds_digest(&mut h, n.adt.holds);
        h.u32(vn);
        for v in vs..vs + vn {
            let (fs, fnn) = s.variants[v as usize];
            h.u32(fnn);
            for f in fs..fs + fnn {
                holds_digest(&mut h, s.fields[f as usize].1);
            }
        }
        reads.push(Read { fact, answer: Some(h.finish()) });
    }
}

fn unmarked() -> LinearAdt {
    LinearAdt { mark: Mark::None, holds: Holds::default(), is_enum: false, variants: 0, boxed: false, holder: false }
}

/// What callee `k` does to a marked value it is given by value. A member's impl head is made
/// when the store lacks it; one that cannot be made is no answer (`Err`), never `Plain`.
fn callee_kind<'n, S: NamesSource<'n>>(r: &mut Records<'_, 'n, S>, langs: BorrowLangs, ok_variant: Option<tc::ItemKey>, k: tc::ItemKey) -> Result<Callee, FactUnread> {
    let member = match r.keys.origin(k) {
        Some(Origin::Member { container, name, .. }) => {
            let name: &str = name;
            let to_closure = RESULT_TO_CLOSURE.contains(&name);
            Some((*container, name == "leak", name == "new", RESULT_DISCARDS.contains(&name) || to_closure, to_closure))
        }
        _ => None,
    };
    let Some((container, leak, new, discards, to_closure)) = member else {
        return Ok(match ItemShown::of(r.names, &*r.keys, k).path() {
            Some("core::mem::forget" | "core::mem::drop") => Callee::Forgets,
            _ => Callee::Plain,
        });
    };
    if !(leak || new || discards) {
        return Ok(Callee::Plain);
    }
    if !r.store.impls.contains_key(&container) {
        let Some(lib) = r.keys.library_in(r.names, container) else {
            return Err(FactUnread::Unmade { item: container, why: AdtUnmade::NoLibraryKey, what: "the container of a callee the linearity check classifies" });
        };
        // A trait's member is none of the inherent methods named; the trait's head is made
        // already (the call resolved through it). Anything else is an impl, made here.
        if r.store.maps.traits.contains_key(&lib) || r.store.trait_defs.contains_key(&container) {
            return Ok(Callee::Plain);
        }
        super::ensure_fact(r, container, Want::Impl(lib), "the impl of a callee the linearity check classifies")?;
    }
    let Some(imp) = r.store.impls.get(&container) else {
        return Ok(Callee::Plain);
    };
    if imp.trait_.is_some() {
        return Ok(Callee::Plain);
    }
    let Ok(tc::PNode::Adt(self_adt, _)) = r.store.tys.view().node(imp.self_ty) else {
        return Ok(Callee::Plain);
    };
    if (leak && langs.owned_box == Some(self_adt)) || (new && langs.manually_drop == Some(self_adt)) {
        return Ok(Callee::Forgets);
    }
    if !discards {
        return Ok(Callee::Plain);
    }
    if !r.store.adts.contains_key(&self_adt) {
        let Some(lib) = r.keys.library_in(r.names, self_adt) else {
            return Err(FactUnread::Unmade { item: self_adt, why: AdtUnmade::NoLibraryKey, what: "the self type of a callee the linearity check classifies" });
        };
        super::ensure_fact(r, self_adt, Want::Adt(lib), "the self type of a callee the linearity check classifies")?;
    }
    let is_result = ok_variant.is_some_and(|ok| r.store.adts.get(&self_adt).is_some_and(|row| row.variants.iter().any(|v| v.key == ok)));
    Ok(match (is_result, to_closure) {
        (true, true) => Callee::ErrorToClosure,
        (true, false) => Callee::DiscardsError,
        (false, _) => Callee::Plain,
    })
}

fn words(kind: LinearKind, must_handle: bool) -> &'static str {
    match (kind, must_handle) {
        (LinearKind::Dropped, false) => {
            "a linear value is dropped here (its scope, a temporary, an overwrite's old value or an early exit such as `?` ends while it is live); it must be consumed (a `#[blaze::consumes]` method of its type) or returned; a `DropWith` type needs an explicit `free`/`drop_with` call: implicit `DropWith` is not built"
        }
        (LinearKind::Dropped, true) => {
            "a must-handle error is dropped here; propagate it (`?`, `return Err(e)`), match it by variant, or give it to `bstd::error::ignored`"
        }
        (LinearKind::Overwritten, _) => "a value is overwritten while it holds a linear or must-handle value: the old value is dropped; consume it first",
        (LinearKind::BehindRef, _) => {
            "a value holding a linear or must-handle value is written or dropped behind a reference: the old value is dropped where the check cannot follow it"
        }
        (LinearKind::Forgotten, _) => {
            "a linear or must-handle value is given to `mem::forget`, `mem::drop`, `ManuallyDrop::new` or `Box::leak`, which drop or leak it on purpose; consume it"
        }
        (LinearKind::Discarded, _) => {
            "a must-handle error is dropped by a `Result` method that discards the `Err` (`ok`, `unwrap_or`, `unwrap_or_default`, `map_or`, `or`, `and`, or `unwrap_or_else`/`map_or_else` given no closure expression); propagate it or match it by variant"
        }
        (LinearKind::HeldByFnClosure, _) => {
            "a linear or must-handle value is captured by value into an `Fn`/`FnMut` closure: its body reaches the value through `&self` and cannot consume it, so the closure's drop drops it; move it in an `FnOnce` closure that consumes it, or capture it by reference (linear.md rule 8)"
        }
        (LinearKind::InCoroutine, _) => {
            "a linear value is live at this `.await`: the future may be dropped here, where no code of the body runs to consume it (linear.md rule 5); consume it before the `.await`"
        }
        (LinearKind::InAsyncBlock, _) => {
            "a linear or must-handle value is named in an `async` block nested in the body or an `async` closure: those bodies are not checked for linearity yet, so this is refused"
        }
        (LinearKind::FromConst, _) => "a linear or must-handle value is read from a `const` or `static`: each read is a new value no code consumes",
    }
}

/// The linearity check of the body's own flow and of each closure naming a marked value, filed
/// into `verdict`: its findings as `linear` and `must_handle`, or the one reason it did not run
/// to its end as the refusal. Nothing when the gathered facts already refuse the body (the
/// caller files that refusal next) or the body names no marked type. `show` (the borrow
/// check's `check_borrows_shown`): each flow's rows and their bits per statement, as the pass
/// saw them (linear.rs `Pass::show_rows`).
#[expect(clippy::too_many_arguments, reason = "the records, the body and its types, the gathered facts and lang items, the three outputs and the allocator")]
pub(super) fn check_body<'n, 'a, S: NamesSource<'n>>(
    r: &mut Records<'_, 'n, S>,
    body: &Body<'n>,
    done: &tc::Checked<'_>,
    facts: &BorrowFacts<'a>,
    langs: BorrowLangs,
    reads: &mut AVec<'a, Read>,
    verdict: &mut BorrowVerdict<'a>,
    show: Option<&mut dyn core::fmt::Write>,
    alloc: Alloc<'a>,
) {
    if !facts.unknown().is_empty() || facts.unread().is_some() {
        return;
    }
    let s = match summaries(r, body, done, langs, reads, alloc) {
        Ok(Some(s)) => s,
        Ok(None) => return,
        Err(why) => {
            if verdict.refused.is_none() {
                verdict.refused = Some(BorrowRefused::FactUnread(why));
            }
            return;
        }
    };
    let reader = r.store.regions.reader(alloc);
    // The owner's flow again, then each closure naming a marked value as its own flow (linear.rs
    // rule 8); a nested async block's body is flagged by kind (`LinearKind::InAsyncBlock`).
    // `borrows_of` checks each nested body's borrows in this same verdict, so the lowering lays
    // their values instead of refusing the body (`Form::Closure { why: BodiesUnchecked }`: 1,031
    // bodies of check-13, and the one `Form::AsyncBlock`).
    let lowering = super::super::borrows_nested::NestedFacts::new(facts.read_by(&reader, r.store.tys.view()));
    let tys = match body.tys.view(&r.store.tys) {
        Ok(t) => t,
        Err(e) => {
            if verdict.refused.is_none() {
                verdict.refused = Some(BorrowRefused::TypeTable(e));
            }
            return;
        }
    };
    let view = body.typeck.view(tys);
    let refused = match check_linear(&view, done, &lowering, &s, show, alloc) {
        Ok(LinearOutcome::NoLinear) => None,
        Ok(LinearOutcome::Checked(found)) => {
            for &LinearFinding { lo, hi, kind, must_handle } in found.iter() {
                let code = if must_handle { "must_handle" } else { "linear" };
                verdict.findings.push(BorrowDiagnostic { start: lo, end: hi, code, text: words(kind, must_handle), borrowed: None, kept: None });
            }
            None
        }
        Err(NotChecked::Lowering(refusal)) => Some(BorrowRefused::Lower(refusal)),
        // Not a head the store failed to make (`summaries` refuses those before the check):
        // an ADT asked past what was gathered, named by its path and where it was met.
        Err(NotChecked::Fact { adt, at }) => {
            use core::fmt::Write;
            let mut path = Words::EMPTY;
            let _ = write!(path, "{}", ItemShown::of_in(r.names, &*r.keys, &*r.store, adt));
            Some(BorrowRefused::LinearUngathered { adt, path, at })
        }
        Err(NotChecked::Bound { what, limit }) => Some(BorrowRefused::Bound(blaze_flow::Bound::Passes { what, limit })),
        Err(NotChecked::Untyped(_)) => Some(BorrowRefused::FactUnread(FactUnread::Malformed { item: body.owner, what: "a place row the linearity check reads, with no type" })),
    };
    if let Some(why) = refused
        && verdict.refused.is_none()
    {
        verdict.refused = Some(why);
    }
}
