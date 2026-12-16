//! The crate's tests. The oracle is a truth table over at most 10 variables: every operation
//! equals the table's, equal tables are equal ids, export then import gives equal bytes and an
//! equal id, `implies` is inclusion, `sat_count` the popcount, the cover covers exactly. Each
//! planted bug ([`CondPlant`]) is caught by its control, by the invariant it names, and the
//! arena's node cap is drawn down to its smallest legal value and reached.
//!
//! A simulated case takes its arena from a frame of its own ([`case_frame`]), dropped when the
//! case ends: an arena never frees, and thousands of cases in the process's test arena would
//! keep every case's diagrams. A single test takes `blaze_own::testing::arena()`.

use core::fmt;
use std::{format, string::String, vec::Vec as StdVec};

use blaze_mem::{Frame, Tag};
use blaze_own::cap::CompactVec;
use blaze_own::{Alloc, Arena, DropWith, LinearGuard, planted::Planted};
use blaze_sim::{Broken, Config, NoPlant, Point, Tape, check, controls};

use crate::cfg::{self, Op};
use crate::isop::Cover;
use crate::portable::{export, import};
use crate::{
    Atom, Bdd, Cond, CondError, CondPlant, ImportError, Limits, PlantedBdd, Space, SpaceBuilder,
    Var, VarKey,
};

mod space;

fn output<'a, T: Copy + 'a>(alloc: Alloc<'a>) -> LinearGuard<CompactVec<T>, impl FnOnce(CompactVec<T>) + 'a> {
    LinearGuard::new(CompactVec::<T>::new(), move |v: CompactVec<T>| v.drop_with(alloc))
}

const MOST_VARS: usize = 10;

/// A truth table: bit `j` is the function at the assignment whose bit `i` is variable `i`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Tt {
    n: usize,
    w: [u64; 1 << (MOST_VARS - 6)],
}

impl Tt {
    fn rows(n: usize) -> usize {
        1 << n
    }

    fn from_fn(n: usize, f: impl Fn(usize) -> bool) -> Tt {
        let mut t = Tt { n, w: [0; 1 << (MOST_VARS - 6)] };
        for j in 0..Tt::rows(n) {
            if f(j) {
                t.w[j / 64] |= 1 << (j % 64);
            }
        }
        t
    }

    fn get(&self, j: usize) -> bool {
        self.w[j / 64] >> (j % 64) & 1 == 1
    }

    fn var(n: usize, i: usize) -> Tt {
        Tt::from_fn(n, |j| j >> i & 1 == 1)
    }

    fn map2(self, o: Tt, f: impl Fn(bool, bool) -> bool) -> Tt {
        Tt::from_fn(self.n, |j| f(self.get(j), o.get(j)))
    }

    fn not(self) -> Tt {
        Tt::from_fn(self.n, |j| !self.get(j))
    }

    fn restrict(self, i: usize, v: bool) -> Tt {
        Tt::from_fn(self.n, |j| self.get(if v { j | 1 << i } else { j & !(1 << i) }))
    }

    fn depends(self, i: usize) -> bool {
        self.restrict(i, false) != self.restrict(i, true)
    }

    fn count(self) -> u128 {
        self.w.iter().map(|w| u128::from(w.count_ones())).sum()
    }

    fn within(self, o: Tt) -> bool {
        (0..Tt::rows(self.n)).all(|j| !self.get(j) || o.get(j))
    }
}

/// The invariants the truth-table oracle checks; `op` names the operation that made the
/// condition.
#[derive(Clone, PartialEq, Eq, Debug)]
enum CondBroken {
    /// A condition is not its operation's truth table.
    TableDiffers { op: &'static str },
    /// Two conditions of equal tables have different ids (by any path, the Shannon rebuild
    /// among them).
    DifferentIds { op: &'static str, one: Cond, other: Cond },
    /// `implies` is not inclusion of the tables.
    ImpliesNotInclusion { op: &'static str },
    /// `disjoint` is not an empty intersection of the tables.
    DisjointNotEmpty { op: &'static str },
    /// `sat_count` is not the table's popcount within `valid`.
    SatCountNotPopcount { op: &'static str },
    /// `any_sat`'s answer or witness does not satisfy the table within `valid`.
    NoWitness { op: &'static str },
    /// `support` is not the variables the table depends on.
    Support { op: &'static str, listed: StdVec<u16>, depends: StdVec<u16> },
    /// The portable form was refused on import.
    PortableRefused { op: &'static str, error: ImportError },
    /// The portable form came back as another id in its own arena.
    PortableOtherId { op: &'static str },
    /// The portable form written from a fresh arena is other bytes, or another function.
    PortableOtherBytes { op: &'static str },
    /// The cover is not exactly its condition.
    CoverInexact { op: &'static str },
    /// The cover holds a cube without which it is still exact.
    CoverRedundant { op: &'static str },
    /// A drawn cfg predicate did not parse.
    CfgUnparsed { text: String, error: String },
    /// A cfg predicate lowered to another function than its value under every assignment.
    CfgLoweredWrong { text: String },
    /// An atom outside the space was not reported absent, or one inside it was.
    CfgAbsent { text: String, atom: String },
    /// An arena holds more nodes than its cap, or refused below it.
    NodeCap { nodes: usize, cap: u32 },
}

impl fmt::Display for CondBroken {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            CondBroken::TableDiffers { op } => write!(f, "{op} differs from its table"),
            CondBroken::DifferentIds { op, one, other } => {
                write!(f, "equal tables, different ids: {op} {one:?} and {other:?}")
            }
            CondBroken::ImpliesNotInclusion { op } => write!(f, "implies is not inclusion for {op}"),
            CondBroken::DisjointNotEmpty { op } => {
                write!(f, "disjoint is not an empty intersection for {op}")
            }
            CondBroken::SatCountNotPopcount { op } => write!(f, "sat_count is not the popcount for {op}"),
            CondBroken::NoWitness { op } => write!(f, "any_sat gave no satisfying witness for {op}"),
            CondBroken::Support { op, listed, depends } => {
                write!(f, "support {listed:?} is not the variables {op} depends on {depends:?}")
            }
            CondBroken::PortableRefused { op, error } => write!(f, "portable: {op}: {error}"),
            CondBroken::PortableOtherId { op } => write!(f, "portable: {op} came back as another id"),
            CondBroken::PortableOtherBytes { op } => {
                write!(f, "portable: {op} wrote other bytes from another arena")
            }
            CondBroken::CoverInexact { op } => write!(f, "the cover of {op} is not exactly it"),
            CondBroken::CoverRedundant { op } => write!(f, "the cover of {op} has a redundant cube"),
            CondBroken::CfgUnparsed { text, error } => write!(f, "`{text}` did not parse: {error}"),
            CondBroken::CfgLoweredWrong { text } => write!(f, "`{text}` lowered to another function"),
            CondBroken::CfgAbsent { text, atom } => {
                write!(f, "`{text}`: the unset atom {atom} was not reported absent")
            }
            CondBroken::NodeCap { nodes, cap } => {
                write!(f, "the arena holds {nodes} nodes against its cap of {cap}")
            }
        }
    }
}

fn harness(e: impl fmt::Display) -> Broken<CondBroken> {
    Broken::Harness(format!("{e}"))
}

/// `Ok` when `held`, else the invariant `broken`.
fn holds(held: bool, broken: impl FnOnce() -> CondBroken) -> Result<(), Broken<CondBroken>> {
    match held {
        true => Ok(()),
        false => Err(Broken::Oracle(broken())),
    }
}

/// A space of `n` switches `v00`, `v01`, ...: their names sort in index order, so variable `i`
/// is `v{i}`.
fn switches<'a>(arena: Arena<'a>, n: usize) -> Space<'a> {
    let mut b = SpaceBuilder::new();
    let names = ["v00", "v01", "v02", "v03", "v04", "v05", "v06", "v07", "v08", "v09"];
    for name in &names[..n] {
        b.switch(arena, Atom::flag(name)).unwrap_or_else(|e| panic!("{e}"));
    }
    b.build(arena).unwrap_or_else(|e| panic!("{e}"))
}

/// The frame one simulated case builds in: its arena is `frame.arena()`, and everything the
/// case made goes when the frame drops at the case's end.
fn case_frame() -> Result<Frame, Broken<CondBroken>> {
    Frame::new(Tag::Other).map_err(harness)
}

fn table<P: Planted<CondPlant>>(bdd: &PlantedBdd<'_, P>, c: Cond, n: usize) -> Tt {
    Tt::from_fn(n, |j| bdd.eval(c, |v| j >> v.index() & 1 == 1))
}

/// The table's function built a second way: Shannon expansion over the rows, through `ite`.
fn from_table<'a, P: Planted<CondPlant>>(arena: Arena<'a>, bdd: &mut PlantedBdd<'a, P>, t: Tt) -> Result<Cond, CondError> {
    let mut level: StdVec<Cond> = (0..Tt::rows(t.n)).map(|j| if t.get(j) { Cond::TRUE } else { Cond::FALSE }).collect();
    for i in (0..t.n).rev() {
        let x = bdd.var(arena, Var::new(i as u16))?;
        let half = 1 << i;
        let mut next = StdVec::with_capacity(half);
        for j in 0..half {
            next.push(bdd.ite(arena, x, level[j | half], level[j])?);
        }
        level = next;
    }
    Ok(level[0])
}

/// One case: random operations on a pool of conditions and their tables, then every check;
/// every arena it makes takes `plant` ([`NoPlant`] for the clean run).
fn ops_match_tables<P: Planted<CondPlant>>(tape: &Tape, plant: P) -> Result<(), Broken<CondBroken>> {
    let frame = case_frame()?;
    let arena = frame.arena();
    let n = 1 + tape.index(MOST_VARS, "variables");
    let space = switches(arena, n);
    let cache_bits = 1 + tape.index(10, "cache bits") as u8;
    let mut bdd = PlantedBdd::new_planted(arena, n, Limits { nodes: 1 << 20, cache_bits }, plant).map_err(harness)?;
    let mut pool: StdVec<(Cond, Tt, &'static str)> = StdVec::from([
        (Cond::TRUE, Tt::from_fn(n, |_| true), "true"),
        (Cond::FALSE, Tt::from_fn(n, |_| false), "false"),
    ]);
    for i in 0..n {
        let c = bdd.var(arena, Var::new(i as u16)).map_err(harness)?;
        pool.push((c, Tt::var(n, i), "var"));
    }
    for _ in 0..tape.below(40, "operations") {
        let pick = |label| tape.index(pool.len(), label);
        let (a, b, c) = (pool[pick("a")], pool[pick("b")], pool[pick("c")]);
        let got = match tape.below(7, "operation") {
            0 => (bdd.and(arena, a.0, b.0).map_err(harness)?, a.1.map2(b.1, |x, y| x && y), "and"),
            1 => (bdd.or(arena, a.0, b.0).map_err(harness)?, a.1.map2(b.1, |x, y| x || y), "or"),
            2 => (a.0.not(), a.1.not(), "not"),
            3 => {
                let t = Tt::from_fn(n, |j| if a.1.get(j) { b.1.get(j) } else { c.1.get(j) });
                (bdd.ite(arena, a.0, b.0, c.0).map_err(harness)?, t, "ite")
            }
            4 => (bdd.xor(arena, a.0, b.0).map_err(harness)?, a.1.map2(b.1, |x, y| x != y), "xor"),
            5 => {
                let i = tape.index(n, "restricted");
                let v = tape.coin("value");
                (bdd.restrict(arena, a.0, Var::new(i as u16), v).map_err(harness)?, a.1.restrict(i, v), "restrict")
            }
            _ => {
                let vars: StdVec<usize> = (0..n).filter(|_| tape.one_in(3, "quantified")).collect();
                let qs: StdVec<Var> = vars.iter().map(|&i| Var::new(i as u16)).collect();
                let t = vars.iter().fold(a.1, |t, &i| t.restrict(i, false).map2(t.restrict(i, true), |x, y| x || y));
                (bdd.exists(arena, a.0, &qs).map_err(harness)?, t, "exists")
            }
        };
        pool.push(got);
    }
    // Every operation equals its table.
    for &(c, t, op) in &pool {
        holds(table(&bdd, c, n) == t, || CondBroken::TableDiffers { op })?;
    }
    // Equal tables are equal ids, built by any path.
    for (i, &(ci, ti, op)) in pool.iter().enumerate() {
        for &(cj, tj, _) in &pool[..i] {
            holds((ti == tj) == (ci == cj), || CondBroken::DifferentIds { op, one: ci, other: cj })?;
        }
    }
    let rebuilt_from = if n <= 6 { 0 } else { pool.len().saturating_sub(4) };
    for &(c, t, op) in &pool[rebuilt_from..] {
        let again = from_table(arena, &mut bdd, t).map_err(harness)?;
        holds(again == c, || CondBroken::DifferentIds { op, one: c, other: again })?;
    }
    let valid = pool[tape.index(pool.len(), "valid")];
    let alloc = arena.alloc();
    let mut support = output::<Var>(alloc);
    let mut witness = output::<(Var, bool)>(alloc);
    let mut bytes = output::<u8>(alloc);
    let mut again = output::<u8>(alloc);
    let mut cover = Cover::new();
    for &(c, t, op) in &pool {
        let other = pool[tape.index(pool.len(), "other")];
        let implies = bdd.implies(arena, c, other.0).map_err(harness)?;
        holds(implies == t.within(other.1), || CondBroken::ImpliesNotInclusion { op })?;
        let disjoint = bdd.disjoint(arena, c, other.0).map_err(harness)?;
        holds(disjoint == (t.map2(other.1, |x, y| x && y).count() == 0), || CondBroken::DisjointNotEmpty { op })?;
        let within = t.map2(valid.1, |x, y| x && y);
        let count = bdd.sat_count(arena, c, valid.0).map_err(harness)?;
        holds(count == within.count(), || CondBroken::SatCountNotPopcount { op })?;
        let found = with alloc = alloc { bdd.any_sat(arena, c, valid.0, &mut witness).map_err(harness)? };
        let row = witness.iter().filter(|(_, on)| *on).fold(0usize, |j, (v, _)| j | 1 << v.index());
        holds(found == (within.count() > 0) && (!found || within.get(row)), || CondBroken::NoWitness { op })?;
        with alloc = alloc { bdd.support(arena, c, &mut support).map_err(harness)? };
        let depends: StdVec<u16> = (0..n).filter(|&i| t.depends(i)).map(|i| i as u16).collect();
        let listed: StdVec<u16> = support.iter().map(|v| v.index()).collect();
        if listed != depends {
            return Err(Broken::Oracle(CondBroken::Support { op, listed, depends }));
        }
        // Portable: into this arena gives the id; into a fresh one, equal bytes back.
        with alloc = alloc { export(arena, &mut bdd, &space, c, &mut bytes).map_err(harness)? };
        let same = import(arena, &mut bdd, &space, &bytes)
            .map_err(|error| Broken::Oracle(CondBroken::PortableRefused { op, error }))?;
        holds(same == c, || CondBroken::PortableOtherId { op })?;
        let mut fresh =
            PlantedBdd::new_planted(arena, n, Limits { nodes: 1 << 16, cache_bits: 8 }, plant).map_err(harness)?;
        let there = import(arena, &mut fresh, &space, &bytes)
            .map_err(|error| Broken::Oracle(CondBroken::PortableRefused { op, error }))?;
        with alloc = alloc { export(arena, &mut fresh, &space, there, &mut again).map_err(harness)? };
        holds(again.as_slice() == bytes.as_slice() && table(&fresh, there, n) == t, || {
            CondBroken::PortableOtherBytes { op }
        })?;
        // The cover: exactly the function, and no cube can go.
        let r = cover.compute(arena, &mut bdd, c, c, 1 << 20).map_err(harness)?;
        let cubes = cover_tables(&cover, n);
        let union = cubes.iter().fold(Tt::from_fn(n, |_| false), |u, t| u.map2(*t, |x, y| x || y));
        holds(r == c && union == t, || CondBroken::CoverInexact { op })?;
        for skip in 0..cubes.len() {
            let rest = cubes
                .iter()
                .enumerate()
                .filter(|(i, _)| *i != skip)
                .fold(Tt::from_fn(n, |_| false), |u, (_, t)| u.map2(*t, |x, y| x || y));
            holds(rest != t, || CondBroken::CoverRedundant { op })?;
        }
    }
    Ok(())
}

fn cover_tables(cover: &Cover<'_>, n: usize) -> StdVec<Tt> {
    (0..cover.len())
        .map(|at| {
            let lits: StdVec<(Var, bool)> = cover.cube(at).collect();
            Tt::from_fn(n, |j| lits.iter().all(|(v, pos)| (j >> v.index() & 1 == 1) == *pos))
        })
        .collect()
}

blaze_sim::plants! {
    /// The bugs planted in the arena, each with the invariant of the truth-table oracle that
    /// must catch it.
    enum ArenaControl breaks CondBroken {
        /// The arena as it is.
        None,
        /// A function and its negation stop sharing a node: two ids for one table.
        UniqueSkipsComplement => CondBroken::DifferentIds { .. },
        /// An `ite` answered from another `ite`'s cache entry: a condition off its table.
        IteCacheSkipsElse => CondBroken::TableDiffers { .. },
        /// `restrict` takes the other cofactor: the restricted condition off its table.
        RestrictWrongBranch => CondBroken::TableDiffers { op: "restrict" },
    }
}

impl ArenaControl {
    /// The arena's plant this control plants.
    fn planted(self) -> CondPlant {
        match self {
            ArenaControl::None => CondPlant::None,
            ArenaControl::UniqueSkipsComplement => CondPlant::UniqueSkipsComplement,
            ArenaControl::IteCacheSkipsElse => CondPlant::IteCacheSkipsElse,
            ArenaControl::RestrictWrongBranch => CondPlant::RestrictWrongBranch,
        }
    }
}

#[test]
fn operations_equal_their_truth_tables() {
    check(Config::cases(400), |tape| ops_match_tables(tape, NoPlant));
}

#[test]
fn every_arena_plant_is_caught_by_its_invariant() {
    controls(Config::cases(2000), |tape, plant: ArenaControl| ops_match_tables(tape, plant.planted()));
}

blaze_sim::points! {
    /// Where the arena's limits simulation has to get.
    enum ArenaPoint {
        /// An operation was refused at the drawn node cap.
        NodeCap,
    }
}

impl blaze_sim::Limits for Limits {
    const SHIPPED: Limits = Limits::SHIPPED;

    fn draw(tape: &Tape) -> Limits {
        Limits {
            nodes: tape.limit(Limits::SHIPPED.nodes, Limits::SMALLEST.nodes, "most nodes"),
            cache_bits: tape.limit(Limits::SHIPPED.cache_bits, Limits::SMALLEST.cache_bits, "cache bits"),
        }
    }
}

/// One case of the limits simulation: the arena's limits drawn, then up to 40 operations over
/// up to 8 variables; every condition made equals its table, the arena never holds more than
/// its cap, and a refusal is the cap's own, at the cap.
fn under_drawn_limits(tape: &Tape) -> Result<(), Broken<CondBroken>> {
    let frame = case_frame()?;
    let arena = frame.arena();
    let limits: Limits = tape.limits();
    let n = 1 + tape.index(8, "variables");
    let mut bdd = Bdd::new_in(arena, n, limits).map_err(harness)?;
    let mut pool: StdVec<(Cond, Tt)> =
        StdVec::from([(Cond::TRUE, Tt::from_fn(n, |_| true)), (Cond::FALSE, Tt::from_fn(n, |_| false))]);
    for _ in 0..tape.below(40, "operations") {
        let a = pool[tape.index(pool.len(), "a")];
        let made = match tape.below(3, "operation") {
            0 => {
                let i = tape.index(n, "variable");
                bdd.var(arena, Var::new(i as u16)).map(|c| (c, Tt::var(n, i)))
            }
            1 => {
                let b = pool[tape.index(pool.len(), "b")];
                bdd.and(arena, a.0, b.0).map(|c| (c, a.1.map2(b.1, |x, y| x && y)))
            }
            _ => {
                let b = pool[tape.index(pool.len(), "b")];
                bdd.xor(arena, a.0, b.0).map(|c| (c, a.1.map2(b.1, |x, y| x != y)))
            }
        };
        let held = bdd.nodes();
        holds(held <= limits.nodes as usize, || CondBroken::NodeCap { nodes: held, cap: limits.nodes })?;
        match made {
            Ok((c, t)) => {
                holds(table(&bdd, c, n) == t, || CondBroken::TableDiffers { op: "an operation under drawn limits" })?;
                pool.push((c, t));
            }
            Err(CondError::NodeCap { cap }) if cap == limits.nodes && held == cap as usize => {
                tape.reach(ArenaPoint::NodeCap);
                return Ok(());
            }
            Err(CondError::NodeCap { cap }) => {
                return Err(Broken::Oracle(CondBroken::NodeCap { nodes: held, cap }));
            }
            Err(other) => return Err(harness(other)),
        }
    }
    Ok(())
}

#[test]
fn the_node_cap_is_drawn_down_to_its_smallest_and_reached() {
    check(Config::cases(400).must_reach_points(<ArenaPoint as Point>::IDS), under_drawn_limits);
}

/// A random predicate as text, and its value under an assignment, by Rust's rules.
fn draw_predicate(tape: &Tape, n: usize, out: &mut String, depth: u32) {
    // Explicit stack: each entry is a predicate still to write, or a closing text.
    enum Todo {
        Pred(u32),
        Text(&'static str),
    }
    let mut todo = StdVec::from([Todo::Pred(depth)]);
    while let Some(next) = todo.pop() {
        match next {
            Todo::Text(t) => out.push_str(t),
            Todo::Pred(d) => match if d == 0 { 0 } else { tape.below(6, "predicate") } {
                0 | 1 => {
                    // `v07` is outside a space of fewer variables: an unset cfg.
                    let i = tape.index(n + 1, "atom");
                    out.push_str(&format!("v{i:02}"));
                }
                2 => {
                    out.push_str("not(");
                    todo.push(Todo::Text(")"));
                    todo.push(Todo::Pred(d - 1));
                }
                3 => out.push_str(if tape.coin("constant") { "true" } else { "false" }),
                f => {
                    out.push_str(if f == 4 { "all(" } else { "any(" });
                    todo.push(Todo::Text(")"));
                    let k = tape.below(4, "operands");
                    for i in 0..k {
                        todo.push(Todo::Pred(d - 1));
                        if i + 1 < k {
                            todo.push(Todo::Text(", "));
                        }
                    }
                }
            },
        }
    }
}

/// Evaluates postfix ops under an assignment of the switches `v00`...
fn eval_ops(ops: &[Op<'_>], n: usize, j: usize) -> bool {
    let mut stack: StdVec<bool> = StdVec::new();
    for op in ops {
        match *op {
            Op::True => stack.push(true),
            Op::False => stack.push(false),
            Op::Atom(a) => {
                let i: usize = a.name[1..].parse().unwrap_or(usize::MAX);
                stack.push(a.value.is_none() && i < n && j >> i & 1 == 1);
            }
            Op::Not => {
                let x = stack.pop().unwrap_or(false);
                stack.push(!x);
            }
            Op::All(k) => {
                let at = stack.len() - k as usize;
                let v = stack[at..].iter().all(|x| *x);
                stack.truncate(at);
                stack.push(v);
            }
            Op::Any(k) => {
                let at = stack.len() - k as usize;
                let v = stack[at..].iter().any(|x| *x);
                stack.truncate(at);
                stack.push(v);
            }
        }
    }
    stack.pop().unwrap_or(false)
}

#[test]
fn a_cfg_predicate_lowers_to_its_value_under_every_assignment() {
    check(Config::cases(400), |tape| -> Result<(), Broken<CondBroken>> {
        let mut text = String::new();
        let frame = case_frame()?;
        let arena = frame.arena();
        let n = 1 + tape.index(7, "variables");
        let space = switches(arena, n);
        let mut bdd = Bdd::new_in(arena, n, Limits::SHIPPED).map_err(harness)?;
        draw_predicate(tape, n, &mut text, 4);
        let expr = cfg::parse(arena, &text).map_err(|e| {
            Broken::Oracle(CondBroken::CfgUnparsed { text: text.clone(), error: format!("{e}") })
        })?;
        let alloc = arena.alloc();
        let mut absent = output::<VarKey>(alloc);
        let c = with alloc = alloc {
            cfg::lower(arena, &expr, &space, "pkg", &mut bdd, &mut absent).map_err(harness)?
        };
        let want = Tt::from_fn(n, |j| eval_ops(expr.ops, n, j));
        holds(table(&bdd, c, n) == want, || CondBroken::CfgLoweredWrong { text: text.clone() })?;
        // The allocation-free reader agrees with the postfix one under every assignment.
        for j in 0..Tt::rows(n) {
            let has = |a: Atom<'_>| {
                let i: usize = a.name[1..].parse().unwrap_or(usize::MAX);
                a.value.is_none() && i < n && j >> i & 1 == 1
            };
            let held = cfg::holds(&text, has).map_err(harness)?;
            holds(held == want.get(j), || CondBroken::CfgLoweredWrong { text: text.clone() })?;
        }
        let atom = format!("v{n:02}");
        holds(text.contains(&atom) != absent.is_empty(), || CondBroken::CfgAbsent { text: text.clone(), atom })?;
        Ok(())
    });
}

#[test]
fn printed_pairs_round_trip_without_interpreting_source_escapes() {
    let arena = blaze_own::testing::arena();
    let atom = Atom::pair("path", "α\\β\"##, unix");
    let mut builder = SpaceBuilder::new();
    builder.switch(arena, atom).unwrap();
    let space = builder.build(arena).unwrap();
    let mut text = String::new();
    crate::isop::write_atom(&space, Var::new(0), "pkg", &mut text).unwrap();
    assert_eq!(cfg::lone_atom(&text), Ok(Some(atom)));
    assert_eq!(cfg::holds(&text, |a| a == atom), Ok(true));
    for bad in [r#"x = "\x61""#, "x = r##\"a\"#", "x = r#\"a\"##"] {
        assert!(cfg::parse(arena, bad).is_err());
        assert!(cfg::holds(bad, |_| true).is_err());
    }
    assert_eq!(cfg::holds("not(false,)", |_| false), Ok(true));
}

#[test]
fn descending_literals_fit_a_linear_node_budget() {
    let arena = blaze_own::testing::arena();
    let space = switches(arena, 10);
    let alloc = arena.alloc();
    for fun in ["all", "any"] {
        let mut bdd = Bdd::new_in(arena, 10, Limits { nodes: 20, cache_bits: 4 }).unwrap();
        let text = format!("{fun}(v09,v08,v07,v06,v05,v04,v03,v02,v01,v00)");
        let expr = cfg::parse(arena, &text).unwrap();
        let mut absent = output::<VarKey>(alloc);
        let result = with alloc = alloc {
            cfg::lower(arena, &expr, &space, "pkg", &mut bdd, &mut absent).unwrap()
        };
        assert_eq!(bdd.eval(result, |v| v.index() == 0), fun == "any");
    }
}

#[test]
fn output_allocation_refusals_release_scratch_and_partial_results() {
    use blaze_own::Erased;
    use blaze_own::testing::{every_failure, heap};

    let frame = Frame::new(Tag::Other).unwrap();
    let arena = frame.arena();
    let space = switches(arena, 2);
    let expr = cfg::parse(arena, "any(missing, all(v00, v01))").unwrap();
    let events = every_failure(&heap().alloc(), |allocator| -> Result<(), CondError> {
        let erased = Erased::new(allocator);
        let alloc = erased.handle();
        let mut bdd = Bdd::new_in(arena, space.len(), Limits { nodes: 16, cache_bits: 2 })?;
        let mut absent = output::<VarKey>(alloc);
        let mut support = output::<Var>(alloc);
        let mut witness = output::<(Var, bool)>(alloc);
        let mut bytes = output::<u8>(alloc);
        with alloc = alloc {
            let f = cfg::lower(arena, &expr, &space, "pkg", &mut bdd, &mut absent)?;
            bdd.support(arena, f, &mut support)?;
            let found = bdd.any_sat(arena, f, Cond::TRUE, &mut witness)?;
            assert!(found);
            export(arena, &mut bdd, &space, f, &mut bytes)?;
        };
        assert_eq!((absent.len(), support.len(), witness.len()), (1, 2, 2));
        assert!(!bytes.is_empty());
        Ok(())
    })
    .unwrap();
    assert!(events >= 4);
}

#[test]
fn malformed_portable_rows_are_refused_by_name() {
    let arena = blaze_own::testing::arena();
    let space = switches(arena, 3);
    let mut bdd = Bdd::new_in(arena, 3, Limits::SHIPPED).unwrap();
    let (a, b) = (bdd.var(arena, Var::new(0)).unwrap(), bdd.var(arena, Var::new(1)).unwrap());
    let f = bdd.xor(arena, a, b).unwrap();
    let alloc = arena.alloc();
    let mut bytes = output::<u8>(alloc);
    with alloc = alloc { export(arena, &mut bdd, &space, f, &mut bytes).unwrap() };
    // Rows: v01 (one node, the root's children's), then v00 (the root).
    assert_eq!(bytes.len(), 8 + 2 * 16);
    let mut bad = |at: usize, value: u32| {
        let mut b: StdVec<u8> = bytes.as_slice().to_vec();
        b[at..at + 4].copy_from_slice(&value.to_le_bytes());
        import(arena, &mut bdd, &space, &b)
    };
    assert_eq!(bad(8 + 8, 4), Err(ImportError::Bounds { row: 1, refers: 2 }));
    assert_eq!(bad(8 + 12, 1), Err(ImportError::Complemented { row: 1 }));
    assert_eq!(bad(8 + 8, 0), Err(ImportError::Redundant { row: 1 }));
    assert_eq!(bad(4, 3), Err(ImportError::Length { len: 40 }));
    assert_eq!(bad(0, 2), Err(ImportError::NotCanonical { row: 2 }));
    let mut b: StdVec<u8> = bytes.as_slice().to_vec();
    b[8..16].copy_from_slice(&7u64.to_le_bytes());
    assert_eq!(import(arena, &mut bdd, &space, &b), Err(ImportError::UnknownVariable { row: 1, key: 7 }));
    // Swap the two rows' variables: the child now tests the earlier variable.
    let mut b: StdVec<u8> = bytes.as_slice().to_vec();
    let (k1, k2) = (b[8..16].to_vec(), b[24..32].to_vec());
    b[8..16].copy_from_slice(&k2);
    b[24..32].copy_from_slice(&k1);
    assert_eq!(import(arena, &mut bdd, &space, &b), Err(ImportError::Order { row: 2 }));
    assert_eq!(import(arena, &mut bdd, &space, &bytes), Ok(f));
}

#[test]
fn the_node_cap_is_a_typed_refusal() {
    let arena = blaze_own::testing::arena();
    let mut bdd = Bdd::new_in(arena, 8, Limits { nodes: 6, cache_bits: 4 }).unwrap();
    let mut acc = Cond::FALSE;
    let mut refused = None;
    for i in 0..8 {
        let x = bdd.var(arena, Var::new(i)).and_then(|x| bdd.xor(arena, acc, x));
        match x {
            Ok(c) => acc = c,
            Err(e) => {
                refused = Some(e);
                break;
            }
        }
    }
    assert_eq!(refused, Some(CondError::NodeCap { cap: 6 }));
}
