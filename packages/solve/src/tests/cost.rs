//! The solver's cost per goal, counted on fixtures (`eval::Stats`): every goal of a fixture is
//! asked of ONE solver, as one body's goals are, and the counters say how much work the answers
//! took. The fixtures are the shapes tempo's check spends its time on (the busy thread's profile
//! of 2026-11-17: structural auto-trait goals walking ADT fields, terms imported, read lists
//! sorted per goal):
//!
//! - `nested`: six levels of generic structs of eight fields each, asked `Send`, `Sized` and
//!   `Clone` at 100 different outer types, and `Send` of a tuple holding one fixed inner type.
//! - `chain`: the goals a method chain `xs.iter().map(f).filter(p).collect::<Vec<_>>()` raises,
//!   for 20 chains, over a world with 30 other `Iterator` impls.
//! - `deep`: 40 impls whose headers differ below the fingerprint's depth.
//!
//! Each fixture's answers are all `yes`; the counters are bounded so a change that brings the
//! cost back fails here with the counters in its message.

use blaze_own::Int as _;
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use blaze_own::Alloc;

use crate::assembly::{Clause, Goal};
use crate::eval::{Answer, Off, Solver, Stats};
use crate::facts::Read;
use crate::term::TypingMode;
use crate::testing::parse::{CheckA, DeclA, parse_file};
use crate::testing::run::PRELUDE;
use crate::testing::tys::TestTys;
use crate::testing::world::{Arena, Scope, World};
use crate::tys::Tys;

/// What one fixture run gave: the counters, each goal's answer, and the reads in the order the
/// solver reported them, with where each goal's start (`starts[i]`).
pub(crate) struct Run {
    pub stats: Stats,
    pub answers: Vec<Answer>,
    pub reads: Vec<Read>,
    pub starts: Vec<usize>,
}

impl Run {
    /// Goal `i`'s reads as a sorted set.
    fn set(&self, i: usize) -> Vec<Read> {
        let hi = self.starts.get(i + 1).copied().unwrap_or(self.reads.len());
        let mut v: Vec<Read> = self.reads[self.starts[i]..hi].to_vec();
        v.sort_unstable();
        v.dedup();
        v
    }
}

/// Solves every goal of the one case in `text` (decls first) with one solver, or with
/// `fresh`, each goal with its own solver and arena (no cache, no fast path).
pub(crate) fn run(text: &str) -> Result<Run, String> {
    run_with(text, false, ON, Feed::Whole)
}

/// How the solver gets its facts in a run.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Feed {
    /// The whole world, nothing ever missing.
    Whole,
    /// [`Shy`] (each question missing at its first ask) with the stop: the evaluation stops
    /// with `Need`, the caller fills it and asks the root again (`Stopping`).
    ShyStop,
    /// [`Shy`] with the pull: the solver fills it where it is met and redoes that step.
    ShyPull,
}

/// The world answering `Missing` to each question until it is filled: the stop path's worst
/// case, every fact a body reads not yet in its cache.
struct Shy<'w> {
    world: &'w World,
    given: std::collections::HashSet<crate::facts::Question>,
}

impl Shy<'_> {
    fn gate(&self, q: crate::facts::Question) -> crate::facts::Fetch<()> {
        if self.given.contains(&q) { Ok(()) } else { Err(crate::facts::Missing) }
    }
}

impl crate::facts::Facts for Shy<'_> {
    fn trait_def(&self, seal: crate::facts::Seal, t: crate::term::Def) -> crate::facts::Fetch<crate::facts::TraitDef<'_>> {
        self.gate(crate::facts::Question::TraitDef(t))?;
        self.world.trait_def(seal, t)
    }
    fn impls(&self, seal: crate::facts::Seal, t: crate::term::Def, shape: crate::term::Shape) -> crate::facts::Fetch<crate::facts::ImplSet<'_>> {
        self.gate(crate::facts::Question::Impls(t, shape))?;
        self.world.impls(seal, t, shape)
    }
    fn impl_header(&self, seal: crate::facts::Seal, i: crate::term::Def) -> crate::facts::Fetch<crate::facts::ImplHeader<'_>> {
        self.gate(crate::facts::Question::ImplHeader(i))?;
        self.world.impl_header(seal, i)
    }
    fn adt(&self, seal: crate::facts::Seal, d: crate::term::Def) -> crate::facts::Fetch<crate::facts::AdtDef<'_>> {
        self.gate(crate::facts::Question::Adt(d))?;
        self.world.adt(seal, d)
    }
    fn fn_sig(&self, seal: crate::facts::Seal, d: crate::term::Def) -> crate::facts::Fetch<crate::facts::FnSigDef<'_>> {
        self.gate(crate::facts::Question::FnSig(d))?;
        self.world.fn_sig(seal, d)
    }
    fn assoc(&self, seal: crate::facts::Seal, d: crate::term::Def) -> crate::facts::Fetch<crate::facts::AssocDef> {
        self.gate(crate::facts::Question::Assoc(d))?;
        self.world.assoc(seal, d)
    }
    fn opaque(&self, seal: crate::facts::Seal, d: crate::term::Def) -> crate::facts::Fetch<crate::facts::OpaqueDef<'_>> {
        // One fact, two kinds of question (`Question::OpaqueHidden`): either fill gives it.
        self.gate(crate::facts::Question::Opaque(d)).or_else(|_| self.gate(crate::facts::Question::OpaqueHidden(d)))?;
        self.world.opaque(seal, d)
    }
    fn lang(&self, seal: crate::facts::Seal, l: crate::term::Lang) -> crate::facts::Fetch<Option<crate::term::Def>> {
        self.gate(crate::facts::Question::Lang(l))?;
        self.world.lang(seal, l)
    }
    fn is_local(&self, seal: crate::facts::Seal, d: crate::term::Def) -> crate::facts::Fetch<bool> {
        self.gate(crate::facts::Question::IsLocal(d))?;
        self.world.is_local(seal, d)
    }
    /// Its question names the caller's terms, not the arguments: answered at once.
    fn const_holds(&self, seal: crate::facts::Seal, cond: crate::term::Def, args: &[crate::term::Ty]) -> crate::facts::Fetch<crate::facts::ConstHolds> {
        self.world.const_holds(seal, cond, args)
    }
    fn specializes(&self, seal: crate::facts::Seal, a: crate::term::Def, b: crate::term::Def) -> crate::facts::Fetch<bool> {
        self.gate(crate::facts::Question::Specializes(a, b))?;
        self.world.specializes(seal, a, b)
    }
}

/// The pull over [`Shy`]: a fill gives the question; a second fill of one question is a step
/// that did not see its fill, refused (`false`) so the run fails with the `Need`.
struct ShyPull<'s, 'w>(&'s mut Shy<'w>);

impl<'w, T: Tys> crate::facts::Source<T> for ShyPull<'_, 'w> {
    type Facts = Shy<'w>;
    const PULLS: bool = true;
    fn facts(&self) -> &Shy<'w> {
        &*self.0
    }
    fn fill(&mut self, _tys: &mut T, q: crate::facts::Question) -> bool {
        self.0.given.insert(q)
    }
}

/// The most `Need` rounds the stop path's loop takes for one ask (a fixture reads far fewer).
const MAX_ROUNDS: usize = 1 << 14;

/// `Solver::evaluate` under `feed`: with `ShyStop` the caller's loop, filling each `Need` and
/// asking the root again, as typeck's `InferCtx::evaluate` did.
fn eval_fed(
    feed: Feed,
    solver: &mut Solver<'static>,
    tys: &mut TestTys,
    shy: &mut Shy<'_>,
    goal: Goal,
    reads: &mut blaze_own::Vec<Read, Alloc<'static>>,
) -> Result<Answer, crate::error::Stop> {
    let mode = TypingMode::Analysis;
    match feed {
        Feed::Whole => solver.evaluate(tys, shy.world, mode, goal, reads),
        Feed::ShyPull => solver.evaluate_from(tys, &mut ShyPull(shy), mode, goal, reads),
        Feed::ShyStop => {
            for _ in 0..MAX_ROUNDS {
                match solver.evaluate(tys, &*shy, mode, goal, reads) {
                    Err(crate::error::Stop::Need(q)) if shy.given.insert(q) => {}
                    Ok(answer) => return Ok(answer),
                    Err(stop) => return Err(stop),
                }
            }
            Err(crate::error::Stop::Error(crate::error::SolveError::Limit(crate::error::Limit::Rounds)))
        }
    }
}

/// `Solver::env` under `feed` (see [`eval_fed`]).
fn env_fed(
    feed: Feed,
    solver: &mut Solver<'static>,
    tys: &mut TestTys,
    shy: &mut Shy<'_>,
    clauses: &[Clause],
    reads: &mut blaze_own::Vec<Read, Alloc<'static>>,
) -> Result<crate::assembly::EnvId, crate::error::Stop> {
    match feed {
        Feed::Whole => solver.env(tys, shy.world, clauses, reads),
        Feed::ShyPull => solver.env_from(tys, &mut ShyPull(shy), clauses, reads),
        Feed::ShyStop => {
            for _ in 0..MAX_ROUNDS {
                reads.clear();
                match solver.env(tys, &*shy, clauses, reads) {
                    Err(crate::error::Stop::Need(q)) if shy.given.insert(q) => {}
                    Ok(env) => return Ok(env),
                    Err(stop) => return Err(stop),
                }
            }
            Err(crate::error::Stop::Error(crate::error::SolveError::Limit(crate::error::Limit::Rounds)))
        }
    }
}

/// Every shortcut on.
const ON: Off = Off { summaries: false, prematch: false, memo: false };
/// Every shortcut off: each step as the rules take it.
const PLAIN: Off = Off { summaries: true, prematch: true, memo: true };

/// `off`: the shortcuts turned off (eval.rs `Off`).
fn run_with(text: &str, fresh: bool, off: Off, feed: Feed) -> Result<Run, String> {
    let prelude = parse_file(PRELUDE).map_err(|e| format!("the prelude: {e}"))?;
    let f = parse_file(text).map_err(|e| format!("the fixture: {e}"))?;
    let [case] = f.cases.as_slice() else { return Err(format!("{} cases, want one", f.cases.len())) };
    let mut decls: Vec<(u32, &DeclA)> = Vec::new();
    decls.extend(prelude.decls.iter().map(|(l, d)| (*l, d)));
    decls.extend(f.decls.iter().map(|(l, d)| (*l, d)));
    decls.extend(case.decls.iter().map(|(l, d)| (*l, d)));
    let world = World::build(&decls).map_err(|e| format!("the world: {e}"))?;
    let mut shy = Shy { world: &world, given: std::collections::HashSet::new() };
    let alloc = blaze_own::testing::heap().alloc();
    let mut tys = TestTys::new();
    let mut vars = std::collections::HashMap::new();
    let mut solver = Solver::new_in(alloc);
    solver.turn_off(off);
    let mut reads: blaze_own::Vec<Read, Alloc<'static>> = blaze_own::Vec::new_in(alloc);
    let sc = Scope { params: &case.params, bound: &[] };
    // The case's `env` clauses and its parameters' implicit `Sized`, as run.rs builds them
    // (no `?Sized` here).
    let clauses = |tys: &mut TestTys, vars: &mut std::collections::HashMap<String, crate::term::Ty>| -> Result<Vec<Clause>, String> {
        let mut out: Vec<Clause> = Vec::new();
        let mut a = Arena { tys, vars };
        for p in &case.env {
            world.names.pred(&mut a, sc, case.line, p, &mut out).map_err(|e| format!("the env: {e}"))?;
        }
        let sized: Vec<bool> = case.params.iter().map(|_| false).collect();
        world.names.case_sized(&mut a, case.line, &sized, &mut out).map_err(|e| format!("the env: {e}"))?;
        Ok(out)
    };
    let cl0 = clauses(&mut tys, &mut vars)?;
    let mut env = env_fed(feed, &mut solver, &mut tys, &mut shy, &cl0, &mut reads).map_err(|s| format!("the env: {s:?}"))?;
    reads.clear();
    let mut answers = Vec::new();
    let mut starts = Vec::new();
    for g in &case.goals {
        let CheckA::Goal(p) = &g.check else { return Err(format!("line {}: not a goal", g.line)) };
        if fresh {
            tys = TestTys::new();
            vars = std::collections::HashMap::new();
            solver = Solver::new_in(alloc);
            solver.turn_off(off);
            let mut scratch: blaze_own::Vec<Read, Alloc<'static>> = blaze_own::Vec::new_in(alloc);
            let cl = clauses(&mut tys, &mut vars)?;
            env = env_fed(feed, &mut solver, &mut tys, &mut shy, &cl, &mut scratch).map_err(|s| format!("the env: {s:?}"))?;
        }
        starts.push(reads.len());
        let mut cl: Vec<Clause> = Vec::new();
        {
            let mut a = Arena { tys: &mut tys, vars: &mut vars };
            world.names.pred(&mut a, sc, g.line, p, &mut cl).map_err(|e| format!("line {}: {e}", g.line))?;
        }
        let [c] = cl.as_slice() else { return Err(format!("line {}: a goal is one predicate", g.line)) };
        let snap = tys.snapshot();
        let a = eval_fed(feed, &mut solver, &mut tys, &mut shy, Goal { env, pred: c.pred, bound: c.bound }, &mut reads)
            .map_err(|s| format!("line {}: the solver stopped: {s:?}", g.line))?;
        tys.rollback_to(snap);
        answers.push(a);
    }
    Ok(Run { stats: solver.stats(), answers, reads: reads.iter().copied().collect(), starts })
}

/// The two claims, per goal:
///
/// - with the solver's caches (one solver for all goals: the task cache, the ground fast path,
///   the read log's folding, the summaries' table) a goal's answer and read set equal those
///   of a fresh solver: what a goal answers and is valid by does not depend on what was asked
///   before it (rule 25);
/// - with the shortcuts and without (the auto-trait summaries, every step a goal of its own;
///   the header pre-match, every header imported) the answers are equal (rule 78), and so
///   are the read sets of every `yes`; a summary walks every field, so for a goal that fails
///   its set may hold more than the goal-by-goal walk read before its first failing field (a
///   larger read list is valid by more facts, never fewer: rule 21).
fn same_reads(name: &str, text: &str) {
    let get = |fresh: bool, off: Off| match run_with(text, fresh, off, Feed::Whole) {
        Ok(r) => r,
        Err(e) => panic!("{name} (fresh {fresh}, off {off:?}): {e}"),
    };
    let (shared, fresh, plain) = (get(false, ON), get(true, ON), get(true, PLAIN));
    assert_eq!(shared.answers, fresh.answers, "{name}: answers differ with the cache");
    assert_eq!(fresh.answers, plain.answers, "{name}: answers differ with the summaries");
    for i in 0..shared.answers.len() {
        let (a, b, c) = (shared.set(i), fresh.set(i), plain.set(i));
        assert!(a == b, "{name}: goal {i} reads {} with the cache and {} without: {a:?} vs {b:?}", a.len(), b.len());
        if fresh.answers[i] == Answer::Yes {
            assert!(b == c, "{name}: goal {i} reads {} with the summaries and {} without: {b:?} vs {c:?}", b.len(), c.len());
        } else {
            let missing: Vec<&Read> = c.iter().filter(|r| b.binary_search(r).is_err()).collect();
            assert!(missing.is_empty(), "{name}: goal {i} ({:?}) misses reads with the summaries: {missing:?}", fresh.answers[i]);
        }
    }
}

#[test]
fn cost_reads_equal_without_cache_nested() {
    same_reads("nested", &nested_text());
}

#[test]
fn cost_reads_equal_without_cache_chain() {
    same_reads("chain", &chain_text());
}

/// Goals where a summary must NOT see through a type, mixed answers: an inner ADT with a
/// negative impl, one whose explicit impl's where-clause fails, a raw pointer, PhantomData of
/// a `!Send`, a self-recursive ADT, a local auto trait with a negative impl two levels down,
/// a where-clause of the trait in scope. Answers and reads must equal those with no summary.
fn controls_text() -> String {
    let mut s = String::new();
    s.push_str("struct L<T>(Option<Box<L<T>>>, T)\n");
    s.push_str("struct W1<T>(Option<T>, (u8, T), [T; 2])\n");
    s.push_str("struct W2<T>(W1<T>, Box<W1<T>>, &'static W1<T>)\n");
    s.push_str("struct C1<T>(Cell<T>, u8)\nstruct C2<T>(Option<C1<T>>)\n");
    s.push_str("struct P1<T>(*const T)\nstruct Ph<T>(PhantomData<T>, u8)\n");
    s.push_str("auto trait Mark\nstruct In(u8)\nimpl !Mark for In\nstruct O1<T>(T, In)\nstruct O2<T>(Option<O1<T>>, T)\n");
    s.push_str("case controls = fixture (cost.rs)\nparams T\nenv T: Send\n");
    for g in [
        "W2<u8>: Send",
        "W2<Rc<u8>>: Send",
        "W2<Rc<u8>>: Sync",
        "W2<String>: Sync",
        "W2<L<u8>>: Send",
        "W2<L<Rc<u8>>>: Send",
        "C2<u8>: Send",
        "C2<u8>: Sync",
        "C2<Rc<u8>>: Send",
        "P1<u8>: Send",
        "P1<Rc<u8>>: Send",
        "Ph<Rc<u8>>: Send",
        "Ph<u8>: Sync",
        "O2<u8>: Mark",
        "O2<u16>: Send",
        "W2<T>: Send",
        "W2<T>: Sync",
    ] {
        s.push_str(&format!("goal {g} => yes\n"));
    }
    s
}

#[test]
fn cost_summary_controls_equal_without_summary() {
    same_reads("controls", &controls_text());
}

/// 40 impls of one trait whose headers differ only at depth four (`Box<Box<Box<Kj>>>`), below
/// what the fingerprint sees (an argument's head and its first children's): every header
/// survives the prefilter, and before the pre-match each was imported and related. With
/// `controls`, goals the pre-match must let through: an inference variable at the depth the
/// impls differ (ambiguous), an impl parameter there, and a repeated impl parameter whose two
/// uses disagree (the relation refuses it, not the pre-match).
fn deep_text(controls: bool) -> String {
    let mut s = String::new();
    s.push_str("trait Tr\n");
    for j in 0..40 {
        s.push_str(&format!("struct D{j}(u8)\nimpl Tr for Box<Box<Box<D{j}>>>\n"));
    }
    s.push_str("trait Tw<A>\nimpl<T> Tw<T> for Box<Box<Box<T>>>\nimpl<T> Tw<u8> for (Box<T>, Box<T>)\n");
    s.push_str("case deep = fixture (cost.rs)\n");
    for j in 0..40 {
        s.push_str(&format!("goal Box<Box<Box<D{j}>>>: Tr => yes\n"));
    }
    if controls {
        s.push_str("goal Box<Box<Box<?X>>>: Tr => yes\n");
        s.push_str("goal Box<Box<Box<u16>>>: Tr => yes\n");
        s.push_str("goal Box<Box<Box<D3>>>: Tw<D3> => yes\n");
        s.push_str("goal Box<Box<Box<D3>>>: Tw<D4> => yes\n");
        s.push_str("goal (Box<D1>, Box<D1>): Tw<u8> => yes\n");
        s.push_str("goal (Box<D1>, Box<D2>): Tw<u8> => yes\n");
    }
    s
}

#[test]
fn cost_prematch_controls_equal_without_prematch() {
    same_reads("deep", &deep_text(true));
}

/// The read log's segments against a plain model: a push into the open segment keeps it a set,
/// a close folds a finished segment into its parent's as a set union, a truncate drops a
/// suffix. Driven by a seeded generator over a few ids, so ids repeat across segments.
#[test]
fn cost_seglog_matches_model() {
    use crate::readlog::SegLog;
    let alloc = blaze_own::testing::heap().alloc();
    let mut seed: u64 = 0x9e37_79b9_7f4a_7c15;
    let mut next = |n: u64| {
        seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
        (seed >> 33) % n
    };
    for _ in 0..200 {
        let mut log = SegLog::new_in(alloc);
        // Each open segment tracks its start and one membership bit per id in 0..12.
        let mut model: Vec<u32> = Vec::new();
        let mut parents: Vec<(usize, u16)> = Vec::new();
        let (mut lo, mut seen) = (0usize, 0u16);
        for _ in 0..300 {
            match next(10) {
                0..=5 => {
                    let id = next(12).truncate_to::<u32>();
                    if let Err(e) = log.push(lo.truncate_to::<u32>(), id) {
                        panic!("push: {e:?}");
                    }
                    let bit = 1u16 << id;
                    if seen & bit == 0 {
                        seen |= bit;
                        model.push(id);
                    }
                }
                6 | 7 => {
                    parents.push((lo, seen));
                    lo = model.len();
                    seen = 0;
                }
                8 if !parents.is_empty() => {
                    let Some((parent, parent_seen)) = parents.pop() else {
                        panic!("missing parent segment");
                    };
                    log.close(parent.truncate_to::<u32>(), lo.truncate_to::<u32>());
                    let tail: Vec<u32> = model.split_off(lo);
                    for id in tail {
                        if parent_seen & (1u16 << id) == 0 {
                            model.push(id);
                        }
                    }
                    lo = parent;
                    seen |= parent_seen;
                }
                _ => {
                    // A rerun: the open segment starts over.
                    log.truncate(lo);
                    model.truncate(lo);
                    seen = 0;
                }
            }
            assert_eq!(log.from(0), model.as_slice(), "the log left the model");
        }
    }
}

/// Six levels of generic structs, eight fields each; `K0..K99` the outer types.
pub(crate) fn nested_text() -> String {
    let mut s = String::new();
    s.push_str("struct N0<T>(T, u8, u16, u32, u64, String, Vec<T>, Option<T>)\n");
    for i in 1..6 {
        let n = format!("N{}<T>", i - 1);
        s.push_str(&format!(
            "struct N{i}<T>({n}, Option<{n}>, Box<{n}>, Vec<{n}>, ({n}, u8), (u16, {n}), Option<Box<{n}>>, T)\n"
        ));
    }
    for i in 0..6 {
        s.push_str(&format!("impl<T: Clone> Clone for N{i}<T>\n"));
    }
    for k in 0..100 {
        s.push_str(&format!("struct K{k}(u8)\nimpl Clone for K{k}\n"));
    }
    s.push_str("case nested = fixture (cost.rs)\n");
    for k in 0..100 {
        s.push_str(&format!("goal N5<K{k}>: Send => yes\n"));
        s.push_str(&format!("goal (N5<u8>, K{k}): Send => yes\n"));
        s.push_str(&format!("goal N5<K{k}>: Sized => yes\n"));
        s.push_str(&format!("goal N5<K{k}>: Clone => yes\n"));
    }
    s
}

/// The goals of 20 method chains `xs.iter().map(f).filter(p).collect::<Vec<_>>()`.
pub(crate) fn chain_text() -> String {
    let mut s = String::new();
    s.push_str("struct Iter<T>(T)\nstruct Map<I, F>(I, F)\nstruct Filter<I, P>(I, P)\n");
    s.push_str("impl<T> Iterator for Iter<T> { type Item = T; }\n");
    s.push_str("impl<I: Iterator, F: FnMut<(<I as Iterator>::Item,)>> Iterator for Map<I, F> { type Item = <F as FnOnce<(<I as Iterator>::Item,)>>::Output; }\n");
    s.push_str("impl<I: Iterator, P: FnMut<(<I as Iterator>::Item,)>> Iterator for Filter<I, P> { type Item = <I as Iterator>::Item; }\n");
    s.push_str("trait FromIterator<A>\nimpl<T> FromIterator<T> for Vec<T>\n");
    for j in 0..30 {
        s.push_str(&format!("struct F{j}<T>(T)\nimpl<T> Iterator for F{j}<T> {{ type Item = T; }}\n"));
    }
    s.push_str("case chain = fixture (cost.rs)\n");
    let elems = ["u8", "u16", "u32", "u64", "i8", "i16", "i32", "i64", "String", "char"];
    for c in 0..20 {
        let e = elems[c % elems.len()];
        let e2 = elems[(c + 3) % elems.len()];
        let f = format!("closure#{}<fnmut, fn(({e},)) -> {e2}, ()>", 2 * c);
        let p = format!("closure#{}<fnmut, fn(({e2},)) -> u8, ()>", 2 * c + 1);
        let m = format!("Map<Iter<{e}>, {f}>");
        let fl = format!("Filter<{m}, {p}>");
        s.push_str(&format!("goal Iter<{e}>: Iterator => yes\n"));
        s.push_str(&format!("goal {m}: Iterator => yes\n"));
        s.push_str(&format!("goal <{m} as Iterator>::Item == ?A{c} => yes\n"));
        s.push_str(&format!("goal {fl}: Iterator => yes\n"));
        s.push_str(&format!("goal <{fl} as Iterator>::Item == ?B{c} => yes\n"));
        s.push_str(&format!("goal Vec<{e2}>: FromIterator<{e2}> => yes\n"));
    }
    s
}

fn show(name: &str, r: &Run) -> String {
    let s = r.stats;
    format!(
        "{name}: goals {} evaluations {} distinct {} frames {} cache_hits {} fast_path {} candidates {} impl_candidates {} terms_imported {} adt_fields {} read_sorts {} reads_sorted {} reads_folded {} auto_summaries {} summary_fields {} impl_header_mismatch {} impl_prematch_rejected {} reads_out {}",
        r.answers.len(),
        s.evaluations,
        s.distinct_goals,
        s.frames,
        s.cache_hits,
        s.fast_path,
        s.candidates,
        s.impl_candidates,
        s.terms_imported,
        s.adt_fields,
        s.read_sorts,
        s.reads_sorted,
        s.reads_folded,
        s.auto_summaries,
        s.summary_fields,
        s.impl_header_mismatch,
        s.impl_prematch_rejected,
        r.reads.len()
    )
}

fn all_yes(name: &str, r: &Run) {
    for (i, a) in r.answers.iter().enumerate() {
        assert_eq!(*a, Answer::Yes, "{name}: goal {i} answers {a:?} ({})", show(name, r));
    }
}

/// The counters of both fixtures, in one line each (the cost report the lane quotes).
#[test]
fn cost_fixture_counters() {
    let n = match run(&nested_text()) {
        Ok(r) => r,
        Err(e) => panic!("nested: {e}"),
    };
    let c = match run(&chain_text()) {
        Ok(r) => r,
        Err(e) => panic!("chain: {e}"),
    };
    let d = match run(&deep_text(false)) {
        Ok(r) => r,
        Err(e) => panic!("deep: {e}"),
    };
    let d0 = match run_with(&deep_text(false), false, Off { summaries: false, prematch: true, memo: false }, Feed::Whole) {
        Ok(r) => r,
        Err(e) => panic!("deep without the pre-match: {e}"),
    };
    all_yes("nested", &n);
    all_yes("chain", &c);
    all_yes("deep", &d);
    let line = format!(
        "COUNTERS\n{}\n{}\n{}\n{}",
        show("nested", &n),
        show("chain", &c),
        show("deep (no pre-match)", &d0),
        show("deep", &d)
    );
    // Ceilings, lowered by each step that lowers a counter (a rise fails here). Before the
    // lane (green bb4733274b): nested frames 4444, terms_imported 16154, adt_fields 7171,
    // read_sorts 4444 holding 195843 reads; chain frames 361, terms_imported 1083, read_sorts
    // 361 holding 12493. The read log (step 1): no sort, 82579 and 4453 ids folded. The
    // auto-trait summaries (step 3): nested frames 703, terms_imported 700, adt_fields 0,
    // 110 summaries (one per ADT and trait: N0..N5, K0..K99 and the prelude's).
    let ceil = |name: &str, got: u64, max: u64| assert!(got <= max, "{name}: {got} over its ceiling {max}\n{line}");
    ceil("nested frames", n.stats.frames, 703);
    ceil("nested terms_imported", n.stats.terms_imported, 700);
    ceil("nested adt_fields", n.stats.adt_fields, 0);
    ceil("nested reads_sorted", n.stats.reads_sorted, 0);
    ceil("nested reads_folded", n.stats.reads_folded, 1433);
    ceil("nested auto_summaries", n.stats.auto_summaries, 110);
    ceil("chain frames", c.stats.frames, 361);
    ceil("chain terms_imported", c.stats.terms_imported, 1083);
    ceil("chain reads_sorted", c.stats.reads_sorted, 0);
    ceil("chain reads_folded", c.stats.reads_folded, 4453);
    // Each distinct goal is proven by one frame: a second frame for one goal is the cache
    // failing.
    ceil("nested frames over distinct goals", n.stats.frames, n.stats.distinct_goals);
    ceil("chain frames over distinct goals", c.stats.frames, c.stats.distinct_goals);
    // The header pre-match (step 4): without it, deep imports 6400 terms and relates 1560
    // headers that fail; with it, 160 terms, and the 1560 are refused in place.
    ceil("deep (no pre-match) impl_header_mismatch", d0.stats.impl_header_mismatch, 1560);
    ceil("deep terms_imported", d.stats.terms_imported, 160);
    ceil("deep impl_header_mismatch", d.stats.impl_header_mismatch, 0);
    assert_eq!(d.stats.impl_prematch_rejected, 1560, "deep: the pre-match refused other than the 1560 failing headers\n{line}");
}

/// The pull against the stop (rule 78), over the world that lacks every fact at its first ask
/// ([`Shy`]): each goal's answer and read set equal the whole world's under both; the stop
/// path did stop (the control: without the shy world nothing is pulled or stopped for), and
/// the pull ran every frame once, as many as the whole world's run, none abandoned.
fn pull_equals_stop(name: &str, text: &str) {
    let get = |feed: Feed| match run_with(text, false, ON, feed) {
        Ok(r) => r,
        Err(e) => panic!("{name} ({feed:?}): {e}"),
    };
    let (whole, stop, pull) = (get(Feed::Whole), get(Feed::ShyStop), get(Feed::ShyPull));
    let line = format!(
        "{name}: frames whole {} stop {} pull {}; need_stops stop {} pull {}; abandoned stop {} pull {}; pulls {}",
        whole.stats.frames,
        stop.stats.frames,
        pull.stats.frames,
        stop.stats.need_stops,
        pull.stats.need_stops,
        stop.stats.frames_abandoned,
        pull.stats.frames_abandoned,
        pull.stats.pulls
    );
    std::println!("PULL {line}");
    assert_eq!(whole.answers, stop.answers, "{line}: answers differ with the stop");
    assert_eq!(whole.answers, pull.answers, "{line}: answers differ with the pull");
    for i in 0..whole.answers.len() {
        let (a, b, c) = (whole.set(i), stop.set(i), pull.set(i));
        assert!(a == b, "{line}: goal {i} reads {a:?} with the whole world and {b:?} with the stop");
        assert!(a == c, "{line}: goal {i} reads {a:?} with the whole world and {c:?} with the pull");
    }
    assert_eq!((whole.stats.need_stops, whole.stats.pulls), (0, 0), "{line}: the whole world stopped or pulled");
    assert!(stop.stats.need_stops > 0, "{line}: the shy world never stopped the stop path");
    assert!(pull.stats.pulls > 0, "{line}: the shy world never pulled");
    assert_eq!((pull.stats.need_stops, pull.stats.frames_abandoned), (0, 0), "{line}: the pull stopped");
    assert_eq!(pull.stats.frames, whole.stats.frames, "{line}: the pull ran a frame twice");
}

/// The plain-goal memo against the canonical walk (eval.rs `Solver::input_of`, rule 78): equal
/// answers and read sets, each goal asked either walked or skipped (the two sum to the walks
/// without the memo), and a repeated plain goal costs no walk.
fn memo_equals_walk(name: &str, text: &str) {
    const NO_MEMO: Off = Off { summaries: false, prematch: false, memo: true };
    for feed in [Feed::Whole, Feed::ShyPull] {
        let get = |off: Off| match run_with(text, false, off, feed) {
            Ok(r) => r,
            Err(e) => panic!("{name} (off {off:?}): {e}"),
        };
        let (memo, walk) = (get(ON), get(NO_MEMO));
        let line = format!(
            "{name}: walked {} skipped {} with the memo, walked {} without",
            memo.stats.canonicalized, memo.stats.canon_skipped, walk.stats.canonicalized
        );
        std::println!("MEMO {line}");
        assert_eq!(memo.answers, walk.answers, "{line}: answers differ with the memo");
        for i in 0..memo.answers.len() {
            let (a, b) = (memo.set(i), walk.set(i));
            assert!(a == b, "{line}: goal {i} reads {a:?} with the memo and {b:?} without");
        }
        assert_eq!(walk.stats.canon_skipped, 0, "{line}: the memo ran while off");
        assert_eq!(memo.stats.canonicalized + memo.stats.canon_skipped, walk.stats.canonicalized, "{line}: goals asked differ");
        assert!(memo.stats.canon_skipped > 0, "{line}: no goal was found by its plain key");
        assert_eq!(memo.stats.frames, walk.stats.frames, "{line}: frames differ with the memo");
    }
}

#[test]
fn memo_equals_walk_nested() {
    memo_equals_walk("nested", &nested_text());
}

#[test]
fn memo_equals_walk_chain() {
    memo_equals_walk("chain", &chain_text());
}

#[test]
fn memo_equals_walk_deep() {
    memo_equals_walk("deep", &deep_text(true));
}

#[test]
fn memo_equals_walk_controls() {
    memo_equals_walk("controls", &controls_text());
}

#[test]
fn pull_equals_stop_nested() {
    pull_equals_stop("nested", &nested_text());
}

#[test]
fn pull_equals_stop_chain() {
    pull_equals_stop("chain", &chain_text());
}

#[test]
fn pull_equals_stop_deep() {
    pull_equals_stop("deep", &deep_text(true));
}

#[test]
fn pull_equals_stop_controls() {
    pull_equals_stop("controls", &controls_text());
}

/// Tempo's `get_block` (crates/consensus/src/follow/resolver/mod.rs, run a0612: `SolveError::
/// Steps` for `{coroutine}: Send`, the top goal `Send` of an alloy_consensus ADT at depth 30),
/// reduced. The Reference ("Auto traits"): an ADT is `Send` when its fields are; a cycle
/// through an ADT's own fields holds (coinduction). A wide subtree (`Wide`: 68 groups of 64
/// leaves, more than `MAX_NESTED` goals below it) under a ladder of 20 levels where each level
/// names the next level's two ADTs, so each ADT has two parents. The env names `Send` (`T:
/// Send`), so no auto-trait summary sees through a field: each field is a goal, as in tempo's
/// trait impl fns, whose env names `Send` through `Send + Sync` supertraits.
///
/// Before (eval.rs `finish` kept every goal below as a nested goal): `Wide`'s entry had more
/// than `MAX_NESTED`, so it and every entry above it applied only to an empty stack, and each
/// ladder ADT was solved again under each parent: 2^20 solves of `Wide`, `Steps`. Now a
/// cycle-free goal keeps no nested goals and its entry applies anywhere: each distinct goal is
/// solved once. TWINS, decided: `R` (recursive through `Option<Box<R>>`, over the ladder) is
/// `Send`; `Rn`, the same with an `Rc<u8>` field, is NOT `Send` (a real `!Send` field: a
/// decided no, never a limit).
fn wide_text() -> String {
    let mut s = String::new();
    for k in 0..68 * 64 {
        s.push_str(&format!("struct K{k}(u8)\n"));
    }
    for g in 0..68 {
        let fields: Vec<String> = (0..64).map(|i| format!("K{}", g * 64 + i)).collect();
        s.push_str(&format!("struct G{g}({})\n", fields.join(", ")));
    }
    let groups: Vec<String> = (0..68).map(|g| format!("G{g}")).collect();
    s.push_str(&format!("struct Wide({})\n", groups.join(", ")));
    s.push_str("struct A20(Wide, u8)\nstruct B20(Wide, u16)\n");
    for k in (0..20).rev() {
        s.push_str(&format!("struct A{k}(A{n}, B{n})\nstruct B{k}(B{n}, A{n})\n", n = k + 1));
    }
    s.push_str("struct R(Option<Box<R>>, A0)\n");
    s.push_str("struct Rn(Option<Box<Rn>>, A0, Rc<u8>)\n");
    s.push_str("case wide = fixture (cost.rs)\nparams T\nenv T: Send\n");
    s.push_str("goal A0: Send => yes\n");
    s.push_str("goal R: Send => yes\n");
    s.push_str("goal Rn: Send => no\n");
    s
}

/// On failure panics naming the counters (or the solver's stop: before, `Steps`).
#[test]
fn cost_shared_wide_subtree_is_solved_once() {
    let text = wide_text();
    let r = match run(&text) {
        Ok(r) => r,
        Err(e) => panic!("wide: {e}"),
    };
    let line = show("wide", &r);
    std::println!("WIDE {line}");
    assert_eq!(r.answers, [Answer::Yes, Answer::Yes, Answer::No], "wide: `A0` and `R` are Send, `Rn` (an `Rc<u8>` field) is not\n{line}");
    // Each distinct goal is solved once, but `Rn`'s cycle reruns once (its first answer `no`
    // differs from the coinductive start `yes`): its members are solved again, a handful.
    assert!(r.stats.frames <= r.stats.distinct_goals + 8, "wide: a goal was solved more than once\n{line}");
    // The same answers and read sets with a fresh solver per goal and with every shortcut off.
    same_reads("wide", &text);
}

/// Regression for #2964 (pure cyclic blanket/env graph without `Sized`): `N` non-rigid alias
/// clauses `<V as Conv<Ki>>::Err: Mark` in `env` with a blanket `impl<T, U: Mark> Conv<U> for T {
/// type Err = U }`. Probing `Target: Mark` or `Missing: Mark` enters cycles through every `Ki:
/// Mark`. Before `rebase_provisional`, popping any intermediate cycle head wiped all provisional
/// entries under it, causing O(N!) permutations and `SolveError::Steps` (`4,194,304`). With
/// rebasing, the cyclic SCC settles cleanly in well under 10,000 steps.
#[test]
fn cost_cyclic_user_trait_env_rebases_provisional() {
    let mut s = String::new();
    s.push_str("trait Mark\n");
    s.push_str("trait Conv<T> { type Err; }\n");
    s.push_str("impl<T, U: Mark> Conv<U> for T { type Err = U; }\n");
    s.push_str("struct Target\nimpl Mark for Target\nstruct Missing\n");
    const N: usize = 8;
    for i in 0..N {
        s.push_str(&format!("struct K{i}\nimpl Mark for K{i}\n"));
    }
    s.push_str("case cyclic_env = fixture (cost.rs)\nparams V\n");
    for i in 0..N {
        s.push_str(&format!("env <V as Conv<K{i}>>::Err: Mark\n"));
    }
    s.push_str("goal Target: Mark => yes\n");
    s.push_str("goal Missing: Mark => no\n");

    let r = match run(&s) {
        Ok(r) => r,
        Err(e) => panic!("cyclic_env: {e}"),
    };
    let steps = r.stats.frames + r.stats.candidates + r.stats.reruns;
    let line = show("cyclic_env", &r);
    assert_eq!(r.answers, [Answer::Yes, Answer::No], "cyclic_env: Target holds, Missing does not\n{line}");
    assert!(steps < 10_000, "cyclic_env: expected < 10,000 steps, got {steps}\n{line}");
    same_reads("cyclic_env", &s);
}

/// Regression for #2964 (`memchr-n` + `fearless_simd::Neon` `SimdInt`/`SimdIntElement` with 12
/// `TryFrom<INT, Error: Copy>` bounds): proving `Sized` / `Copy` on rigid SIMD alias types and
/// `isize` under a `ParamEnv` containing elaborated `<Element as Conv<INT>>::Err: Copy + Sized`
/// clauses for all 12 integer types must settle in well under 10,000 steps instead of exhausting
/// `MAX_STEPS` (`4,194,304`).
#[test]
fn cost_simd_blanket_env_chain_settles_bounded() {
    let ints = ["u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "i128", "isize"];
    let mut s = String::new();
    for ty in ints {
        s.push_str(&format!("impl Copy for {ty}\n"));
    }
    s.push_str("trait Conv<T> { type Err; }\n");
    s.push_str("impl<T, U: Copy> Conv<U> for T { type Err = U; }\n");
    s.push_str("trait SimdElem: Copy { type Mask: SimdElem; }\n");
    s.push_str("impl SimdElem for u8 { type Mask = i8; }\n");
    s.push_str("impl SimdElem for i8 { type Mask = i8; }\n");
    s.push_str("trait SimdMask: Copy { type Element: SimdElem; }\n");
    s.push_str("trait SimdBase { type Element: SimdElem; type Mask: SimdMask + Copy; }\n");
    s.push_str("case simd_env = fixture (cost.rs)\nparams V\n");
    s.push_str("env V: SimdBase\n");
    s.push_str("env <V as SimdBase>::Element == u8\n");
    for ty in ints {
        s.push_str(&format!("env <<V as SimdBase>::Element as Conv<{ty}>>::Err: Copy\n"));
        s.push_str(&format!("env <<V as SimdBase>::Element as Conv<{ty}>>::Err: Sized\n"));
        s.push_str(&format!("env <<<V as SimdBase>::Mask as SimdMask>::Element as Conv<{ty}>>::Err: Copy\n"));
        s.push_str(&format!("env <<<V as SimdBase>::Mask as SimdMask>::Element as Conv<{ty}>>::Err: Sized\n"));
    }
    s.push_str("goal <V as SimdBase>::Mask: Sized => yes\n");
    s.push_str("goal <V as SimdBase>::Mask: Copy => yes\n");
    s.push_str("goal isize: Sized => yes\n");
    s.push_str("goal isize: Copy => yes\n");

    let r = match run(&s) {
        Ok(r) => r,
        Err(e) => panic!("simd_env: {e}"),
    };
    let steps = r.stats.frames + r.stats.candidates + r.stats.reruns;
    let line = show("simd_env", &r);
    assert_eq!(r.answers, [Answer::Yes, Answer::Yes, Answer::Yes, Answer::Yes], "simd_env answers\n{line}");
    assert!(steps < 10_000, "simd_env: expected < 10,000 steps, got {steps}\n{line}");
    same_reads("simd_env", &s);
}

/// Issue #1636: Bevy ECS 0.19 `#[derive(QueryData)]` + 1..=15 tuple `WorldQuery`/`QueryData`/
/// `ReadOnlyQueryData`/`ReleaseStateQueryData` impls + 10- and 29-field structs + `Chain` iterators.
fn bevy_query_data_text(n_fields: usize) -> String {
    let mut s = String::new();
    s.push_str("struct ComponentId(u32)\n");
    s.push_str("struct ReadFetch<T>(T)\n");
    s.push_str("struct WriteFetch<T>(T)\n");
    s.push_str("struct Mut<T>(T)\n");
    s.push_str("struct OptionFetch<T>(T)\n");
    s.push_str("struct EcsAccess(u32)\n");
    s.push_str("struct Empty<T>(T)\n");
    s.push_str("struct Once<T>(T)\n");
    s.push_str("struct Chain<A, B>(A, B)\n");
    s.push_str("impl<T> Iterator for Empty<T> { type Item = T; }\n");
    s.push_str("impl<T> Iterator for Once<T> { type Item = T; }\n");
    s.push_str("impl<A: Iterator, B: Iterator> Iterator for Chain<A, B> where <B as Iterator>::Item == <A as Iterator>::Item { type Item = <A as Iterator>::Item; }\n");

    s.push_str("trait Component: Send + Sync\n");
    s.push_str("trait WorldQuery { type Fetch: Clone; type State: Send + Sync; }\n");
    s.push_str("trait QueryData: WorldQuery { type ReadOnly: ReadOnlyQueryData; type Item; }\n");
    s.push_str("trait ReadOnlyQueryData: QueryData\n");
    s.push_str("trait ReleaseStateQueryData: QueryData\n");
    s.push_str("impl<T> Clone for ReadFetch<T>\n");
    s.push_str("impl<T> Clone for WriteFetch<T>\n");
    s.push_str("impl<T: Clone> Clone for OptionFetch<T>\n");

    // Ref, MutRef, Option impls
    s.push_str("impl<T: Component> WorldQuery for &T { type Fetch = ReadFetch<T>; type State = ComponentId; }\n");
    s.push_str("impl<T: Component> QueryData for &T { type ReadOnly = &T; type Item = &T; }\n");
    s.push_str("impl<T: Component> ReadOnlyQueryData for &T\n");
    s.push_str("impl<T: Component> ReleaseStateQueryData for &T\n");

    s.push_str("impl<T: Component> WorldQuery for &mut T { type Fetch = WriteFetch<T>; type State = ComponentId; }\n");
    s.push_str("impl<T: Component> QueryData for &mut T { type ReadOnly = &T; type Item = Mut<T>; }\n");
    s.push_str("impl<T: Component> ReleaseStateQueryData for &mut T\n");

    s.push_str("impl<T: WorldQuery> WorldQuery for Option<T> { type Fetch = OptionFetch<<T as WorldQuery>::Fetch>; type State = <T as WorldQuery>::State; }\n");
    s.push_str("impl<T: QueryData> QueryData for Option<T> { type ReadOnly = Option<<T as QueryData>::ReadOnly>; type Item = Option<<T as QueryData>::Item>; }\n");
    s.push_str("impl<T: ReadOnlyQueryData> ReadOnlyQueryData for Option<T>\n");
    s.push_str("impl<T: ReleaseStateQueryData> ReleaseStateQueryData for Option<T>\n");

    // Tuple impls for arities 2..=15
    for arity in 2..=15usize {
        let params: Vec<String> = (0..arity).map(|i| format!("F{i}")).collect();
        let wq_params: Vec<String> = (0..arity).map(|i| format!("F{i}: WorldQuery")).collect();
        let qd_params: Vec<String> = (0..arity).map(|i| format!("F{i}: QueryData")).collect();
        let ro_params: Vec<String> = (0..arity).map(|i| format!("F{i}: ReadOnlyQueryData")).collect();
        let rs_params: Vec<String> = (0..arity).map(|i| format!("F{i}: ReleaseStateQueryData")).collect();
        let tup = format!("({})", params.join(", "));
        let fetches: Vec<String> = (0..arity).map(|i| format!("<F{i} as WorldQuery>::Fetch")).collect();
        let states: Vec<String> = (0..arity).map(|i| format!("<F{i} as WorldQuery>::State")).collect();
        let ros: Vec<String> = (0..arity).map(|i| format!("<F{i} as QueryData>::ReadOnly")).collect();
        let items: Vec<String> = (0..arity).map(|i| format!("<F{i} as QueryData>::Item")).collect();
        s.push_str(&format!(
            "impl<{}> WorldQuery for {tup} {{ type Fetch = ({}); type State = ({}); }}\n",
            wq_params.join(", "),
            fetches.join(", "),
            states.join(", "),
        ));
        s.push_str(&format!(
            "impl<{}> QueryData for {tup} {{ type ReadOnly = ({}); type Item = ({}); }}\n",
            qd_params.join(", "),
            ros.join(", "),
            items.join(", "),
        ));
        s.push_str(&format!("impl<{}> ReadOnlyQueryData for {tup}\n", ro_params.join(", ")));
        s.push_str(&format!("impl<{}> ReleaseStateQueryData for {tup}\n", rs_params.join(", ")));
    }

    for i in 1..=n_fields {
        s.push_str(&format!("struct C{i}(u32)\nimpl Component for C{i}\n"));
    }

    let field_ty = |i: usize| -> String {
        match i % 3 {
            0 => format!("&C{i}"),
            1 => format!("Option<&C{i}>"),
            _ => format!("&mut C{i}"),
        }
    };

    // 10-element tuple and nested tuple of all n_fields
    let first10: Vec<String> = (1..=10.min(n_fields)).map(&field_ty).collect();
    let tup10 = format!("({})", first10.join(", "));

    // Nested chain of n_fields
    let mut chain = String::from("Empty<EcsAccess>");
    for _ in 1..=n_fields {
        chain = format!("Chain<{chain}, Once<EcsAccess>>");
    }

    s.push_str("case bevy_qd = fixture (cost.rs)\n");
    s.push_str(&format!("goal {tup10}: QueryData => yes\n"));
    s.push_str(&format!("goal {tup10}: ReleaseStateQueryData => yes\n"));
    s.push_str(&format!("goal <{tup10} as QueryData>::ReadOnly == ?R => yes\n"));
    s.push_str(&format!("goal <{tup10} as QueryData>::Item == ?I => yes\n"));
    s.push_str(&format!("goal <{tup10} as WorldQuery>::Fetch == ?F => yes\n"));
    s.push_str(&format!("goal <{tup10} as WorldQuery>::State == ?S => yes\n"));
    s.push_str(&format!("goal <<{tup10} as QueryData>::ReadOnly as QueryData>::Item == ?RI => yes\n"));
    s.push_str(&format!("goal {chain}: Iterator => yes\n"));
    s.push_str(&format!("goal <{chain} as Iterator>::Item == ?CI => yes\n"));
    s
}

#[test]
fn cost_bevy_query_data_10_and_29_fields() {
    for n in [10usize, 29] {
        let text = bevy_query_data_text(n);
        let r = match run(&text) {
            Ok(r) => r,
            Err(e) => panic!("bevy_qd(N={n}): {e}"),
        };
        let line = show(&format!("bevy_qd(N={n})"), &r);
        all_yes(&format!("bevy_qd(N={n})"), &r);
        assert_eq!(r.stats.reruns, 0, "bevy_qd(N={n}) must not rerun cycles\n{line}");
        assert!(r.stats.frames <= 500, "bevy_qd(N={n}): expected <= 500 frames, got {}\n{line}", r.stats.frames);
        assert!(r.stats.cache_hits > 0, "bevy_qd(N={n}): expected cache hits > 0\n{line}");
        same_reads(&format!("bevy_qd(N={n})"), &text);
    }
}

/// Regression for #1636: direct `ParamEnv` match inside a `K`-parameter `QueryData` `ParamEnv`
/// with `<P_i as QueryData>::ReadOnly: ReadOnlyQueryData` and
/// `<<P_i as QueryData>::ReadOnly as WorldQuery>::State == <P_i as WorldQuery>::State` clauses.
/// Before short-circuiting on an unconstrained `Yes` non-global `ParamEnv` match and ordering
/// direct self-type clauses first, `k = 15` took 644 frames / 1,515 candidates / 1 rerun /
/// 643 provisional frames per goal; now it resolves in 1 frame / 1 candidate / 0 reruns.
#[test]
fn cost_bevy_query_data_clique_scaling() {
    for k in [2usize, 5, 10, 15, 29] {
        let mut s = String::new();
        s.push_str("trait WorldQuery { type Fetch: Clone; type State: Send + Sync; }\n");
        s.push_str("trait QueryData: WorldQuery { type ReadOnly: ReadOnlyQueryData; type Item; }\n");
        s.push_str("trait ReadOnlyQueryData: QueryData\n");
        s.push_str("impl<T: WorldQuery> WorldQuery for Option<T> { type Fetch = Option<<T as WorldQuery>::Fetch>; type State = <T as WorldQuery>::State; }\n");
        s.push_str("impl<T: QueryData> QueryData for Option<T> { type ReadOnly = Option<<T as QueryData>::ReadOnly>; type Item = Option<<T as QueryData>::Item>; }\n");
        s.push_str("case qd_clique = fixture (cost.rs)\n");
        let pnames: Vec<String> = (0..k).map(|i| format!("P{i}")).collect();
        s.push_str(&format!("params {}\n", pnames.join(" ")));
        for i in 0..k {
            // Put alias clauses BEFORE direct `P{i}: QueryData` to verify 3-tier ordering is
            // independent of `ParamEnv` clause order.
            s.push_str(&format!("env <P{i} as QueryData>::ReadOnly: ReadOnlyQueryData\n"));
            s.push_str(&format!("env <<P{i} as QueryData>::ReadOnly as WorldQuery>::State == <P{i} as WorldQuery>::State\n"));
            s.push_str(&format!("env P{i}: QueryData\n"));
        }
        s.push_str(&format!("goal P{}: QueryData => yes\n", k - 1));
        let r = match run(&s) {
            Ok(r) => r,
            Err(e) => panic!("qd_clique(k={k}): {e}"),
        };
        let line = show(&format!("qd_clique(k={k})"), &r);
        all_yes(&format!("qd_clique(k={k})"), &r);
        assert_eq!(r.stats.frames, 1, "qd_clique(k={k}): expected 1 frame\n{line}");
        assert_eq!(r.stats.candidates, 1, "qd_clique(k={k}): expected 1 candidate\n{line}");
        assert_eq!(r.stats.reruns, 0, "qd_clique(k={k}): expected 0 reruns\n{line}");
        assert_eq!(r.stats.provisional, 0, "qd_clique(k={k}): expected 0 provisional\n{line}");
    }
}

/// Regression for #1636: 15-element tuple `QueryData` `ParamEnv` (with elaborated
/// `ReadOnly: ReadOnlyQueryData`, `ReadOnly::State == Self::State`, `State: Send + Sync`,
/// `Fetch: Clone`) + 29-field `BigState`/`BigRoState` structs with alias fields.
/// Before fixing `is_global_ground_goal` (checking normalized `g.self_ty` + `args[1..]`) and
/// `ParamEnv` short-circuiting + direct-match ordering, these goals took 155,000–165,000 frames
/// and 365,000–389,000 candidates EACH (240–255 reruns); after, every goal settles with 0 reruns,
/// 0 provisional frames, and <= 1,200 frames (`(P0..P14): QueryData` drops from 164,281 to 61).
#[test]
fn cost_bevy_query_data_stress_env_and_auto_traits() {
    let mut s = String::new();
    s.push_str("struct ComponentId(u32)\n");
    s.push_str("struct ReadFetch<T>(T)\n");
    s.push_str("struct WriteFetch<T>(T)\n");
    s.push_str("struct Mut<T>(T)\n");
    s.push_str("struct OptionFetch<T>(T)\n");
    s.push_str("trait Component: Send + Sync\n");
    s.push_str("trait WorldQuery { type Fetch: Clone; type State: Send + Sync; }\n");
    s.push_str("trait QueryData: WorldQuery { type ReadOnly: ReadOnlyQueryData; type Item; }\n");
    s.push_str("trait ReadOnlyQueryData: QueryData\n");
    s.push_str("trait ReleaseStateQueryData: QueryData\n");
    s.push_str("impl<T> Clone for ReadFetch<T>\n");
    s.push_str("impl<T> Clone for WriteFetch<T>\n");
    s.push_str("impl<T: Clone> Clone for OptionFetch<T>\n");
    s.push_str("impl<T: Component> WorldQuery for &T { type Fetch = ReadFetch<T>; type State = ComponentId; }\n");
    s.push_str("impl<T: Component> QueryData for &T { type ReadOnly = &T; type Item = &T; }\n");
    s.push_str("impl<T: Component> ReadOnlyQueryData for &T\n");
    s.push_str("impl<T: Component> ReleaseStateQueryData for &T\n");
    s.push_str("impl<T: Component> WorldQuery for &mut T { type Fetch = WriteFetch<T>; type State = ComponentId; }\n");
    s.push_str("impl<T: Component> QueryData for &mut T { type ReadOnly = &T; type Item = Mut<T>; }\n");
    s.push_str("impl<T: Component> ReleaseStateQueryData for &mut T\n");
    s.push_str("impl<T: WorldQuery> WorldQuery for Option<T> { type Fetch = OptionFetch<<T as WorldQuery>::Fetch>; type State = <T as WorldQuery>::State; }\n");
    s.push_str("impl<T: QueryData> QueryData for Option<T> { type ReadOnly = Option<<T as QueryData>::ReadOnly>; type Item = Option<<T as QueryData>::Item>; }\n");
    s.push_str("impl<T: ReadOnlyQueryData> ReadOnlyQueryData for Option<T>\n");
    s.push_str("impl<T: ReleaseStateQueryData> ReleaseStateQueryData for Option<T>\n");

    for arity in 2..=15usize {
        let params: Vec<String> = (0..arity).map(|i| format!("F{i}")).collect();
        let wq_params: Vec<String> = (0..arity).map(|i| format!("F{i}: WorldQuery")).collect();
        let qd_params: Vec<String> = (0..arity).map(|i| format!("F{i}: QueryData")).collect();
        let ro_params: Vec<String> = (0..arity).map(|i| format!("F{i}: ReadOnlyQueryData")).collect();
        let tup = format!("({})", params.join(", "));
        let fetches: Vec<String> = (0..arity).map(|i| format!("<F{i} as WorldQuery>::Fetch")).collect();
        let states: Vec<String> = (0..arity).map(|i| format!("<F{i} as WorldQuery>::State")).collect();
        let ros: Vec<String> = (0..arity).map(|i| format!("<F{i} as QueryData>::ReadOnly")).collect();
        let items: Vec<String> = (0..arity).map(|i| format!("<F{i} as QueryData>::Item")).collect();
        s.push_str(&format!("impl<{}> WorldQuery for {tup} {{ type Fetch = ({}); type State = ({}); }}\n", wq_params.join(", "), fetches.join(", "), states.join(", ")));
        s.push_str(&format!("impl<{}> QueryData for {tup} {{ type ReadOnly = ({}); type Item = ({}); }}\n", qd_params.join(", "), ros.join(", "), items.join(", ")));
        s.push_str(&format!("impl<{}> ReadOnlyQueryData for {tup}\n", ro_params.join(", ")));
    }

    for i in 1..=29 {
        s.push_str(&format!("struct C{i}(u32)\nimpl Component for C{i}\n"));
    }
    let field_ty = |i: usize| -> String {
        match i % 3 {
            0 => format!("&C{i}"),
            1 => format!("Option<&C{i}>"),
            _ => format!("&mut C{i}"),
        }
    };
    let state_fields: Vec<String> = (1..=29).map(|i| format!("<{} as WorldQuery>::State", field_ty(i))).collect();
    let ro_state_fields: Vec<String> = (1..=29).map(|i| format!("<<{} as QueryData>::ReadOnly as WorldQuery>::State", field_ty(i))).collect();
    let fetch_fields: Vec<String> = (1..=29).map(|i| format!("<{} as WorldQuery>::Fetch", field_ty(i))).collect();
    s.push_str("struct Missing(u32)\n");
    s.push_str(&format!("struct BigState({})\n", state_fields.join(", ")));
    s.push_str(&format!("struct BigRoState({})\n", ro_state_fields.join(", ")));
    s.push_str(&format!("struct BigFetch({})\n", fetch_fields.join(", ")));

    s.push_str("case bevy_stress = fixture (cost.rs)\n");
    let pnames: Vec<String> = (0..15).map(|i| format!("P{i}")).collect();
    s.push_str(&format!("params {}\n", pnames.join(" ")));
    for i in 0..15 {
        s.push_str(&format!("env P{i}: QueryData\n"));
        s.push_str(&format!("env P{i}: WorldQuery\n"));
        s.push_str(&format!("env <P{i} as QueryData>::ReadOnly: ReadOnlyQueryData\n"));
        s.push_str(&format!("env <P{i} as QueryData>::ReadOnly: QueryData\n"));
        s.push_str(&format!("env <P{i} as QueryData>::ReadOnly: WorldQuery\n"));
        s.push_str(&format!("env <<P{i} as QueryData>::ReadOnly as WorldQuery>::State == <P{i} as WorldQuery>::State\n"));
        s.push_str(&format!("env <P{i} as WorldQuery>::State: Send\n"));
        s.push_str(&format!("env <P{i} as WorldQuery>::State: Sync\n"));
        s.push_str(&format!("env <P{i} as WorldQuery>::Fetch: Clone\n"));
    }
    let ptup = format!("({})", pnames.join(", "));
    let goals: [(String, Answer, u64); 11] = [
        ("goal BigState: Send => yes\n".into(), Answer::Yes, 1_200),
        ("goal BigState: Sync => yes\n".into(), Answer::Yes, 1_200),
        ("goal BigRoState: Send => yes\n".into(), Answer::Yes, 1_200),
        ("goal BigRoState: Sync => yes\n".into(), Answer::Yes, 1_200),
        (format!("goal {ptup}: QueryData => yes\n"), Answer::Yes, 100),
        (format!("goal <{ptup} as WorldQuery>::State: Send => yes\n"), Answer::Yes, 500),
        (format!("goal <{ptup} as WorldQuery>::State: Sync => yes\n"), Answer::Yes, 500),
        (format!("goal <{ptup} as QueryData>::ReadOnly: ReadOnlyQueryData => yes\n"), Answer::Yes, 250),
        (format!("goal <<{ptup} as QueryData>::ReadOnly as WorldQuery>::State == <{ptup} as WorldQuery>::State => yes\n"), Answer::Yes, 900),
        ("goal Missing: QueryData => no\n".into(), Answer::No, 100),
        ("goal P0: Clone => no\n".into(), Answer::No, 100),
    ];
    for (gi, (gline, want, max_frames)) in goals.iter().enumerate() {
        let mut one = s.clone();
        one.push_str(gline);
        let r = match run(&one) {
            Ok(r) => r,
            Err(e) => panic!("bevy_stress[{gi}]: {e}"),
        };
        let line = show(&format!("bevy_stress[{gi}]"), &r);
        assert_eq!(r.answers, [*want], "bevy_stress[{gi}]\n{line}");
        assert_eq!(r.stats.reruns, 0, "bevy_stress[{gi}]: expected 0 reruns\n{line}");
        assert_eq!(r.stats.provisional, 0, "bevy_stress[{gi}]: expected 0 provisional\n{line}");
        assert!(
            r.stats.frames <= *max_frames,
            "bevy_stress[{gi}]: expected <= {max_frames} frames, got {}\n{line}",
            r.stats.frames
        );
    }
    let mut all_text = s;
    for (gline, _, _) in &goals {
        all_text.push_str(gline);
    }
    same_reads("bevy_stress_all", &all_text);
}

/// Builds a self-contained solver fixture matching `hmac 0.12` + `sha2 0.10` + `digest 0.10` +
/// `typenum`: `CoreWrapper<HmacCore<CoreWrapper<CtVariableCoreWrapper<Sha256VarCore, U32>>>>`
/// with binary `UInt`/`UTerm`/`IsLess<U256>`/`NonZero`/`BlockSizeUser`/`CoreProxy` projections,
/// blanket `Digest` (fails: `HmacCore` is not `Default`/`HashMarker`) and blanket `Mac` (holds).
fn hmac_sha2_text(goal_line: &str) -> String {
    let mut s = String::new();
    // typenum binary integers and comparison traits
    s.push_str("struct UTerm\n");
    s.push_str("struct B0\n");
    s.push_str("struct B1\n");
    s.push_str("struct UInt<U, B>(U, B)\n");
    s.push_str("struct Less\n");
    s.push_str("struct Equal\n");
    s.push_str("struct Greater\n");
    s.push_str("struct True\n");
    s.push_str("struct False\n");
    s.push_str("trait NonZero\n");
    s.push_str("impl NonZero for True\n");
    s.push_str("trait PrivateCmp<Rhs, SoFar> { type Output; }\n");
    s.push_str("impl<SoFar> PrivateCmp<UTerm, SoFar> for UTerm { type Output = SoFar; }\n");
    s.push_str("impl<U, B, SoFar> PrivateCmp<UInt<U, B>, SoFar> for UTerm { type Output = Less; }\n");
    s.push_str("impl<U, B, SoFar> PrivateCmp<UTerm, SoFar> for UInt<U, B> { type Output = Greater; }\n");
    s.push_str("impl<Ul, Ur, SoFar> PrivateCmp<UInt<Ur, B0>, SoFar> for UInt<Ul, B0> where Ul: PrivateCmp<Ur, SoFar> { type Output = <Ul as PrivateCmp<Ur, SoFar>>::Output; }\n");
    s.push_str("impl<Ul, Ur, SoFar> PrivateCmp<UInt<Ur, B1>, SoFar> for UInt<Ul, B1> where Ul: PrivateCmp<Ur, SoFar> { type Output = <Ul as PrivateCmp<Ur, SoFar>>::Output; }\n");
    s.push_str("impl<Ul, Ur, SoFar> PrivateCmp<UInt<Ur, B1>, SoFar> for UInt<Ul, B0> where Ul: PrivateCmp<Ur, Less> { type Output = <Ul as PrivateCmp<Ur, Less>>::Output; }\n");
    s.push_str("impl<Ul, Ur, SoFar> PrivateCmp<UInt<Ur, B0>, SoFar> for UInt<Ul, B1> where Ul: PrivateCmp<Ur, Greater> { type Output = <Ul as PrivateCmp<Ur, Greater>>::Output; }\n");
    s.push_str("trait IsLessPrivate<Rhs, Ord> { type Output; }\n");
    s.push_str("impl<A, B> IsLessPrivate<B, Less> for A { type Output = True; }\n");
    s.push_str("impl<A, B> IsLessPrivate<B, Equal> for A { type Output = False; }\n");
    s.push_str("impl<A, B> IsLessPrivate<B, Greater> for A { type Output = False; }\n");
    s.push_str("trait IsLess<Rhs> { type Output; }\n");
    s.push_str("impl<A, B> IsLess<B> for A where A: PrivateCmp<B, Equal>; A: IsLessPrivate<B, <A as PrivateCmp<B, Equal>>::Output> { type Output = <A as IsLessPrivate<B, <A as PrivateCmp<B, Equal>>::Output>>::Output; }\n");
    s.push_str("trait IsLessOrEqualPrivate<Rhs, Ord> { type Output; }\n");
    s.push_str("impl<A, B> IsLessOrEqualPrivate<B, Less> for A { type Output = True; }\n");
    s.push_str("impl<A, B> IsLessOrEqualPrivate<B, Equal> for A { type Output = True; }\n");
    s.push_str("impl<A, B> IsLessOrEqualPrivate<B, Greater> for A { type Output = False; }\n");
    s.push_str("trait IsLessOrEqual<Rhs> { type Output; }\n");
    s.push_str("impl<A, B> IsLessOrEqual<B> for A where A: PrivateCmp<B, Equal>; A: IsLessOrEqualPrivate<B, <A as PrivateCmp<B, Equal>>::Output> { type Output = <A as IsLessOrEqualPrivate<B, <A as PrivateCmp<B, Equal>>::Output>>::Output; }\n");

    let u32_ty = "UInt<UInt<UInt<UInt<UInt<UInt<UTerm, B1>, B0>, B0>, B0>, B0>, B0>";
    let u64_ty = "UInt<UInt<UInt<UInt<UInt<UInt<UInt<UTerm, B1>, B0>, B0>, B0>, B0>, B0>, B0>";
    let u256_ty = "UInt<UInt<UInt<UInt<UInt<UInt<UInt<UInt<UInt<UTerm, B1>, B0>, B0>, B0>, B0>, B0>, B0>, B0>, B0>";

    // digest + crypto-common + hmac traits & wrappers
    s.push_str("struct Eager\n");
    s.push_str("struct Sha256VarCore\n");
    s.push_str("struct CtVariableCoreWrapper<T, OutSize>(T, OutSize)\n");
    s.push_str("struct CoreWrapper<T>(T)\n");
    s.push_str("struct HmacCore<D>(D)\n");
    s.push_str("trait HashMarker\n");
    s.push_str("trait MacMarker\n");
    s.push_str("trait BlockSizeUser { type BlockSize; }\n");
    s.push_str("trait OutputSizeUser { type OutputSize; }\n");
    s.push_str("trait BufferKindUser: BlockSizeUser { type BufferKind; }\n");
    s.push_str("trait CoreProxy { type Core; }\n");
    s.push_str("trait UpdateCore: BlockSizeUser\n");
    s.push_str("trait FixedOutputCore: UpdateCore + OutputSizeUser\n");
    s.push_str("trait VariableOutputCore: UpdateCore + OutputSizeUser + BufferKindUser\n");
    s.push_str("trait Update\n");
    s.push_str("trait FixedOutput: OutputSizeUser\n");
    s.push_str("trait Digest: OutputSizeUser\n");
    s.push_str("trait Mac: OutputSizeUser\n");

    // Sha256VarCore leaf impls
    s.push_str("impl HashMarker for Sha256VarCore\n");
    s.push_str("impl Clone for Sha256VarCore\n");
    s.push_str("impl Default for Sha256VarCore\n");
    s.push_str(&format!("impl BlockSizeUser for Sha256VarCore {{ type BlockSize = {u64_ty}; }}\n"));
    s.push_str(&format!("impl OutputSizeUser for Sha256VarCore {{ type OutputSize = {u32_ty}; }}\n"));
    s.push_str("impl BufferKindUser for Sha256VarCore { type BufferKind = Eager; }\n");
    s.push_str("impl UpdateCore for Sha256VarCore\n");
    s.push_str("impl VariableOutputCore for Sha256VarCore\n");

    // CtVariableCoreWrapper impls
    let ct_where = format!(
        "T: VariableOutputCore; OutSize: IsLessOrEqual<<T as OutputSizeUser>::OutputSize>; <OutSize as IsLessOrEqual<<T as OutputSizeUser>::OutputSize>>::Output: NonZero; <T as BlockSizeUser>::BlockSize: IsLess<{u256_ty}>; <<T as BlockSizeUser>::BlockSize as IsLess<{u256_ty}>>::Output: NonZero"
    );
    s.push_str(&format!("impl<T, OutSize> HashMarker for CtVariableCoreWrapper<T, OutSize> where T: HashMarker; {ct_where}\n"));
    s.push_str(&format!("impl<T, OutSize> Clone for CtVariableCoreWrapper<T, OutSize> where T: Clone; {ct_where}\n"));
    s.push_str(&format!("impl<T, OutSize> Default for CtVariableCoreWrapper<T, OutSize> where {ct_where}\n"));
    s.push_str(&format!("impl<T, OutSize> BlockSizeUser for CtVariableCoreWrapper<T, OutSize> where {ct_where} {{ type BlockSize = <T as BlockSizeUser>::BlockSize; }}\n"));
    s.push_str(&format!("impl<T, OutSize> OutputSizeUser for CtVariableCoreWrapper<T, OutSize> where {ct_where} {{ type OutputSize = OutSize; }}\n"));
    s.push_str(&format!("impl<T, OutSize> BufferKindUser for CtVariableCoreWrapper<T, OutSize> where {ct_where} {{ type BufferKind = <T as BufferKindUser>::BufferKind; }}\n"));
    s.push_str(&format!("impl<T, OutSize> UpdateCore for CtVariableCoreWrapper<T, OutSize> where {ct_where}\n"));
    s.push_str(&format!("impl<T, OutSize> FixedOutputCore for CtVariableCoreWrapper<T, OutSize> where {ct_where}\n"));

    // CoreWrapper impls
    let cw_where = format!(
        "T: BufferKindUser; <T as BlockSizeUser>::BlockSize: IsLess<{u256_ty}>; <<T as BlockSizeUser>::BlockSize as IsLess<{u256_ty}>>::Output: NonZero"
    );
    s.push_str(&format!("impl<T> CoreProxy for CoreWrapper<T> where {cw_where} {{ type Core = T; }}\n"));
    s.push_str(&format!("impl<T> HashMarker for CoreWrapper<T> where T: HashMarker; {cw_where}\n"));
    s.push_str(&format!("impl<T> MacMarker for CoreWrapper<T> where T: MacMarker; {cw_where}\n"));
    s.push_str(&format!("impl<T> Default for CoreWrapper<T> where T: Default; {cw_where}\n"));
    s.push_str(&format!("impl<T> BlockSizeUser for CoreWrapper<T> where T: HashMarker; {cw_where} {{ type BlockSize = <T as BlockSizeUser>::BlockSize; }}\n"));
    s.push_str(&format!("impl<T> OutputSizeUser for CoreWrapper<T> where T: OutputSizeUser; {cw_where} {{ type OutputSize = <T as OutputSizeUser>::OutputSize; }}\n"));
    s.push_str(&format!("impl<T> Update for CoreWrapper<T> where T: UpdateCore; {cw_where}\n"));
    s.push_str(&format!("impl<T> FixedOutput for CoreWrapper<T> where T: FixedOutputCore; <T as BufferKindUser>::BufferKind == Eager; {cw_where}\n"));

    // HmacCore impls (no Default, no HashMarker!)
    let hmac_where = format!(
        "D: CoreProxy; <D as CoreProxy>::Core: HashMarker; <D as CoreProxy>::Core: UpdateCore; <D as CoreProxy>::Core: FixedOutputCore; <D as CoreProxy>::Core: BufferKindUser; <<D as CoreProxy>::Core as BufferKindUser>::BufferKind == Eager; <D as CoreProxy>::Core: Default; <D as CoreProxy>::Core: Clone; <<D as CoreProxy>::Core as BlockSizeUser>::BlockSize: IsLess<{u256_ty}>; <<<D as CoreProxy>::Core as BlockSizeUser>::BlockSize as IsLess<{u256_ty}>>::Output: NonZero"
    );
    s.push_str(&format!("impl<D> MacMarker for HmacCore<D> where {hmac_where}\n"));
    s.push_str(&format!("impl<D> BufferKindUser for HmacCore<D> where {hmac_where} {{ type BufferKind = Eager; }}\n"));
    s.push_str(&format!("impl<D> BlockSizeUser for HmacCore<D> where {hmac_where} {{ type BlockSize = <<D as CoreProxy>::Core as BlockSizeUser>::BlockSize; }}\n"));
    s.push_str(&format!("impl<D> OutputSizeUser for HmacCore<D> where {hmac_where} {{ type OutputSize = <<D as CoreProxy>::Core as OutputSizeUser>::OutputSize; }}\n"));
    s.push_str(&format!("impl<D> UpdateCore for HmacCore<D> where {hmac_where}\n"));
    s.push_str(&format!("impl<D> FixedOutputCore for HmacCore<D> where {hmac_where}\n"));

    // Blanket impls for Digest & Mac
    s.push_str("impl<D: FixedOutput + Default + Update + HashMarker> Digest for D\n");
    s.push_str("impl<T: Update + FixedOutput + MacMarker> Mac for T\n");

    s.push_str("case hmac_sha2 = fixture (cost.rs)\n");
    s.push_str(goal_line);
    s
}

/// Regression for `hmac 0.12` + `sha2 0.10` solver step exhaustion (`4,194,304` steps):
/// when `Digest` and `Mac` are both in scope, probing `Hmac<Sha256>: Digest` (and its `why_no`
/// explanation walk) previously disabled the global cache under `why_on`, re-solving the shared
/// `CoreWrapper`/`HmacCore`/`CtVariableCoreWrapper`/`typenum::IsLess<U256>` sub-DAG
/// exponentially past `MAX_STEPS` (`4,194,304`). With cache reuse for already-proven `Yes` and
/// already-recorded `No` subgoals in `why_no`, both warm and cold `why_no` stay tiny and hit
/// the global cache (Rule 23).
#[test]
fn cost_hmac_sha2_why_no_uses_global_cache() -> Result<(), String> {
    let u32_ty = "UInt<UInt<UInt<UInt<UInt<UInt<UTerm, B1>, B0>, B0>, B0>, B0>, B0>";
    let hmac_sha2 = format!("CoreWrapper<HmacCore<CoreWrapper<CtVariableCoreWrapper<Sha256VarCore, {u32_ty}>>>>");
    let text = hmac_sha2_text(&format!("goal {hmac_sha2}: Mac => yes\ngoal {hmac_sha2}: Digest => no\n"));

    let prelude = parse_file(PRELUDE).map_err(|e| format!("prelude: {e:?}"))?;
    let f = parse_file(&text).map_err(|e| format!("fixture: {e:?}"))?;
    let [case] = f.cases.as_slice() else { panic!("expected one case") };
    let mut decls: Vec<(u32, &DeclA)> = Vec::new();
    decls.extend(prelude.decls.iter().map(|(l, d)| (*l, d)));
    decls.extend(f.decls.iter().map(|(l, d)| (*l, d)));
    decls.extend(case.decls.iter().map(|(l, d)| (*l, d)));
    let world = World::build(&decls).map_err(|e| format!("world: {e:?}"))?;
    let alloc = blaze_own::testing::heap().alloc();

    let parse_goal = |tys: &mut TestTys, vars: &mut std::collections::HashMap<String, crate::term::Ty>, idx: usize|
        -> Result<Clause, String> {
        let CheckA::Goal(p) = &case.goals[idx].check else { panic!("goal") };
        let mut out = Vec::new();
        let mut a = Arena { tys, vars };
        world.names.pred(&mut a, Scope { params: &[], bound: &[] }, case.goals[idx].line, p, &mut out)
            .map_err(|e| format!("pred: {e:?}"))?;
        out.into_iter().next().ok_or_else(|| format!("goal {idx} produced no clause"))
    };

    // Warm solver: normal `evaluate` for `Mac` (Yes) and `Digest` (No), followed by `why_no` on `Digest`.
    let mut tys = TestTys::new();
    let mut vars = std::collections::HashMap::new();
    let mut solver = Solver::new_in(alloc);
    let mut reads: blaze_own::Vec<Read, Alloc<'static>> = blaze_own::Vec::new_in(alloc);
    let env = solver.env(&mut tys, &world, &[], &mut reads).map_err(|e| format!("env: {e:?}"))?;
    let mac_cl = parse_goal(&mut tys, &mut vars, 0)?;
    let digest_cl = parse_goal(&mut tys, &mut vars, 1)?;

    let mac_ans = solver
        .evaluate(&mut tys, &world, TypingMode::Analysis, Goal { env, pred: mac_cl.pred, bound: mac_cl.bound }, &mut reads)
        .map_err(|e| format!("Mac: {e:?}"))?;
    assert_eq!(mac_ans, Answer::Yes, "Hmac<Sha256>: Mac must hold");
    let digest_ans = solver
        .evaluate(&mut tys, &world, TypingMode::Analysis, Goal { env, pred: digest_cl.pred, bound: digest_cl.bound }, &mut reads)
        .map_err(|e| format!("Digest: {e:?}"))?;
    assert_eq!(digest_ans, Answer::No, "Hmac<Sha256>: Digest must not hold");

    let before_warm = solver.stats();
    let warm_why = solver
        .why_no(
            &mut tys, &mut crate::facts::Stopping(&world), TypingMode::Analysis,
            Goal { env, pred: digest_cl.pred, bound: digest_cl.bound }, &mut reads,
        )
        .map_err(|e| format!("warm why_no must not exhaust MAX_STEPS: {e:?}"))?;
    let after_warm = solver.stats();
    let warm_steps = (after_warm.frames - before_warm.frames)
        + (after_warm.candidates - before_warm.candidates)
        + (after_warm.reruns - before_warm.reruns);
    let warm_hits = after_warm.cache_hits - before_warm.cache_hits;
    assert_eq!(warm_why.leaf, crate::why_no::Leaf::NoImpl, "warm why_no leaf: {:?}", warm_why.leaf);
    assert!(warm_why.steps.len() >= 2, "warm why_no chain should descend into failing clause: {:?}", warm_why.steps);
    assert!(warm_hits > 0, "warm why_no must reuse cached Yes subgoals (Rule 23), got 0 hits");
    assert!(warm_steps < 1_000, "warm why_no expected < 1,000 steps, got {warm_steps}");

    // Cold solver: `why_no` directly with an empty global cache must still memoize subgoals.
    let mut cold_tys = TestTys::new();
    let mut cold_vars = std::collections::HashMap::new();
    let mut cold_solver = Solver::new_in(alloc);
    let mut cold_reads: blaze_own::Vec<Read, Alloc<'static>> = blaze_own::Vec::new_in(alloc);
    let cold_env = cold_solver.env(&mut cold_tys, &world, &[], &mut cold_reads).map_err(|e| format!("cold env: {e:?}"))?;
    let cold_digest = parse_goal(&mut cold_tys, &mut cold_vars, 1)?;
    let cold_why = cold_solver
        .why_no(
            &mut cold_tys, &mut crate::facts::Stopping(&world), TypingMode::Analysis,
            Goal { env: cold_env, pred: cold_digest.pred, bound: cold_digest.bound }, &mut cold_reads,
        )
        .map_err(|e| format!("cold why_no must not exhaust MAX_STEPS: {e:?}"))?;
    let cold_st = cold_solver.stats();
    let cold_steps = cold_st.frames + cold_st.candidates + cold_st.reruns;
    assert_eq!(cold_why.leaf, crate::why_no::Leaf::NoImpl, "cold why_no leaf: {:?}", cold_why.leaf);
    assert_eq!(cold_why.steps.len(), warm_why.steps.len(), "cold and warm why_no chains must agree");
    assert!(cold_st.cache_hits > 0, "cold why_no must hit global cache on repeated Yes subgoals (Rule 23)");
    assert!(cold_steps < 5_000, "cold why_no expected < 5,000 steps, got {cold_steps}");
    Ok(())
}

/// Companion regression for `why_maybe`: an ambiguous `Hmac<Sha256>` goal with an unresolved
/// output size reuses cached decided (`Yes`/`No`) subgoals instead of re-solving the `typenum`
/// and `CoreWrapper` DAG exponentially.
#[test]
fn cost_hmac_sha2_why_maybe_uses_global_cache() -> Result<(), String> {
    let hmac_ambig = "CoreWrapper<HmacCore<CoreWrapper<CtVariableCoreWrapper<Sha256VarCore, ?0>>>>";
    let text = hmac_sha2_text(&format!("goal {hmac_ambig}: Mac => maybe\n"));

    let prelude = parse_file(PRELUDE).map_err(|e| format!("prelude: {e:?}"))?;
    let f = parse_file(&text).map_err(|e| format!("fixture: {e:?}"))?;
    let [case] = f.cases.as_slice() else { panic!("expected one case") };
    let mut decls: Vec<(u32, &DeclA)> = Vec::new();
    decls.extend(prelude.decls.iter().map(|(l, d)| (*l, d)));
    decls.extend(f.decls.iter().map(|(l, d)| (*l, d)));
    decls.extend(case.decls.iter().map(|(l, d)| (*l, d)));
    let world = World::build(&decls).map_err(|e| format!("world: {e:?}"))?;
    let alloc = blaze_own::testing::heap().alloc();

    let mut tys = TestTys::new();
    let mut vars = std::collections::HashMap::new();
    let mut solver = Solver::new_in(alloc);
    let mut reads: blaze_own::Vec<Read, Alloc<'static>> = blaze_own::Vec::new_in(alloc);
    let env = solver.env(&mut tys, &world, &[], &mut reads).map_err(|e| format!("env: {e:?}"))?;
    let CheckA::Goal(p) = &case.goals[0].check else { panic!("goal") };
    let mut out = Vec::new();
    {
        let mut a = Arena { tys: &mut tys, vars: &mut vars };
        world.names.pred(&mut a, Scope { params: &[], bound: &[] }, case.goals[0].line, p, &mut out)
            .map_err(|e| format!("pred: {e:?}"))?;
    }
    let cl = out.into_iter().next().ok_or_else(|| String::from("goal produced no clause"))?;

    let ans = solver
        .evaluate(&mut tys, &world, TypingMode::Analysis, Goal { env, pred: cl.pred, bound: cl.bound }, &mut reads)
        .map_err(|e| format!("eval: {e:?}"))?;
    assert!(matches!(ans, Answer::Maybe(_)), "expected Maybe, got {ans:?}");

    let before = solver.stats();
    let why = solver
        .why_maybe(
            &mut tys, &mut crate::facts::Stopping(&world), TypingMode::Analysis,
            Goal { env, pred: cl.pred, bound: cl.bound }, &mut reads,
        )
        .map_err(|e| format!("why_maybe must not exhaust MAX_STEPS: {e:?}"))?;
    let after = solver.stats();
    let steps = (after.frames - before.frames) + (after.candidates - before.candidates) + (after.reruns - before.reruns);
    let hits = after.cache_hits - before.cache_hits;
    assert!(!matches!(why.leaf, crate::why_maybe::Leaf::NotMaybe), "expected ambiguous leaf, got {:?}", why.leaf);
    assert!(hits > 0, "why_maybe must reuse cached decided subgoals (Rule 23), got 0 hits");
    assert!(steps < 2_000, "why_maybe expected < 2,000 steps, got {steps}");
    Ok(())
}
