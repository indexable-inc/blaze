//! The inference variables: a union-find table per kind (type, int, float, const) and the
//! universes of region variables, under one undo log.
//!
//! References: rustc_type_ir/src/infer_ctxt.rs (`InferCtxtLike`: the operations), and rustc's
//! `InferCtxtUndoLogs` with `ena`'s snapshot tables (one log for every table, so a snapshot is
//! one position and a rollback undoes exactly the writes made since it, in O(those writes)).
//!
//! A table is four columns: parent, rank, value (`NONE` while unbound) and universe. Values are
//! row ids of the arena: a type for type, int and float variables (an int variable's value is
//! an integer type), a const for const variables. Writes are logged only while a snapshot is
//! open; with none open, `find` halves paths (writes nobody can roll back to before).

use blaze_own::{Alloc, DropWith, replace_linear};

use blaze_own::cap::Vec;

use crate::guarded::{GuardedVec, guard};
use crate::ids::{Universe, VarKind, ix, row, small};

/// An unbound variable's value.
pub(crate) const NONE: u32 = u32::MAX;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Table {
    Ty = 0,
    Int = 1,
    Float = 2,
    Const = 3,
}

impl Table {
    const ALL: [Table; 4] = [Table::Ty, Table::Int, Table::Float, Table::Const];

    const fn code(self) -> u8 {
        match self {
            Table::Ty => 0,
            Table::Int => 1,
            Table::Float => 2,
            Table::Const => 3,
        }
    }

    const fn at(self) -> usize {
        crate::ids::ix8(self.code())
    }
}

const OP_NEW: u8 = 0;
const OP_PARENT: u8 = 1;
const OP_RANK: u8 = 2;
const OP_VALUE: u8 = 3;
const OP_UNIVERSE: u8 = 4;
const OP_NEW_REGION: u8 = 5;

/// One write, with what it overwrote.
#[derive(Clone, Copy)]
struct Undo {
    table: u8,
    op: u8,
    at: u32,
    was: u32,
}

struct Uf {
    parent: Vec<u32>,
    rank: Vec<u8>,
    value: Vec<u32>,
    universe: Vec<u32>,
}

impl DropWith<Alloc<'_>> for Uf {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        let _universe = guard(self.universe, alloc);
        let _value = guard(self.value, alloc);
        let _rank = guard(self.rank, alloc);
        let _parent = guard(self.parent, alloc);
    }
}

impl Uf {
    fn new() -> Self {
        Uf { parent: Vec::new(), rank: Vec::new(), value: Vec::new(), universe: Vec::new() }
    }

    fn truncate(&mut self, n: usize) {
        self.parent.truncate(n);
        self.rank.truncate(n);
        self.value.truncate(n);
        self.universe.truncate(n);
    }

    fn bytes(&self) -> usize {
        self.parent.capacity() * 4 + self.rank.capacity() + self.value.capacity() * 4 + self.universe.capacity() * 4
    }
}

/// A position to roll the variables back to.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct VarSnapshot {
    log: u32,
    bound: u32,
    universe: Universe,
    depth: usize,
    owner: usize,
    generation: u64,
}

/// A variable of a table, as the binding log names it: its kind and its index in that kind's
/// table (the `a` column of its `TY_VAR`, `INT_VAR`, `FLOAT_VAR` or const `VAR` row).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct VarId {
    pub kind: VarKind,
    pub index: u32,
}

/// A bug the snapshot test plants: the int table's writes are not logged.
#[cfg(test)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Plant {
    Clean,
    ForgetIntUndo,
    /// The binding log misses the int table's bindings.
    ForgetIntBinding,
}

/// The variable tables (see the module).
pub struct Vars<'a> {
    alloc: Alloc<'a>,
    t: [Uf; 4],
    re_universe: Vec<u32>,
    log: Vec<Undo>,
    /// The binding log (see [`Vars::bindings`]).
    bound: Vec<VarId>,
    // A depth can be reused immediately after a rollback. Keep the identity of
    // each live mark, including ancestors a solver can rewind to directly.
    open: Vec<u64>,
    owner: usize,
    generation: u64,
    universe: Universe,
    #[cfg(test)]
    pub(crate) plant: Plant,
}

impl Drop for Vars<'_> {
    fn drop(&mut self) {
        let alloc = self.alloc;
        let _open = GuardedVec::take_from(&mut self.open, alloc);
        let _bound = GuardedVec::take_from(&mut self.bound, alloc);
        let _log = GuardedVec::take_from(&mut self.log, alloc);
        let _re_universe = GuardedVec::take_from(&mut self.re_universe, alloc);
        let [ty, int, float, ct] = &mut self.t;
        let _ct = guard(replace_linear(ct, Uf::new()), alloc);
        let _float = guard(replace_linear(float, Uf::new()), alloc);
        let _int = guard(replace_linear(int, Uf::new()), alloc);
        let _ty = guard(replace_linear(ty, Uf::new()), alloc);
    }
}

impl<'a> Vars<'a> {
    pub fn new_in(alloc: Alloc<'a>) -> Vars<'a> {
        Vars {
            alloc,
            t: [Uf::new(), Uf::new(), Uf::new(), Uf::new()],
            re_universe: Vec::new(),
            log: Vec::new(),
            bound: Vec::new(),
            open: Vec::new(),
            owner: 0,
            generation: 0,
            universe: Universe::ROOT,
            #[cfg(test)]
            plant: Plant::Clean,
        }
    }

    #[inline(always)]
    fn note(&mut self, table: Table, op: u8, at: u32, was: u32) {
        if self.open.is_empty() {
            return;
        }
        #[cfg(test)]
        if self.plant == Plant::ForgetIntUndo && table == Table::Int {
            return;
        }
        with alloc = self.alloc { self.log.push(Undo { table: table.code(), op, at, was }); }
    }

    /// The current universe (`InferCtxtLike::universe`).
    pub fn universe(&self) -> Universe {
        self.universe
    }

    /// Enters a new universe (`InferCtxtLike::create_next_universe`); rolled back with the
    /// snapshot it was made in.
    pub fn create_next_universe(&mut self) -> Universe {
        let Some(next) = self.universe.0.checked_add(1) else { panic!("blaze-ty: universe overflow") };
        self.universe = Universe(next);
        self.universe
    }

    /// A new variable of `table` in `u`.
    pub(crate) fn new_var(&mut self, table: Table, u: Universe) -> u32 {
        let t = &mut self.t[table.at()];
        let Some(id) = row(t.parent.len()) else {
            panic!("blaze-ty: a task's variable table is full (rule 18)")
        };
        with alloc = self.alloc {
            t.parent.push(id);
            t.rank.push(0);
            t.value.push(NONE);
            t.universe.push(u.0);
        }
        self.note(table, OP_NEW, id, 0);
        id
    }

    /// A new region variable in `u`.
    pub(crate) fn new_region_var(&mut self, u: Universe) -> u32 {
        let Some(id) = row(self.re_universe.len()) else {
            panic!("blaze-ty: a task's region variable table is full (rule 18)")
        };
        with alloc = self.alloc {
            self.re_universe.push(u.0);
            if self.in_snapshot() {
                self.log.push(Undo { table: 0, op: OP_NEW_REGION, at: id, was: 0 });
            }
        }
        id
    }

    /// Whether `v` is still an unconstrained singleton variable (never bound to a value and never
    /// unified with any other variable since it was created).
    pub(crate) fn is_singleton(&self, table: Table, v: u32) -> bool {
        let t = &self.t[table.at()];
        let i = ix(v);
        t.parent[i] == v && t.rank[i] == 0 && t.value[i] == NONE
    }

    /// How many variables `table` has.
    pub(crate) fn count(&self, table: Table) -> usize {
        self.t[table.at()].parent.len()
    }

    pub fn region_var_count(&self) -> usize {
        self.re_universe.len()
    }

    /// How many variables of `kind` exist (region variables included), made by the context or
    /// by relating and folding (generalization, instantiation).
    pub fn var_count(&self, kind: VarKind) -> usize {
        match Table::of(kind) {
            Some(t) => self.count(t),
            None => self.re_universe.len(),
        }
    }

    /// The binding log: every variable that stopped being the unbound root of its class, in
    /// the order it happened. A bind logs the class's root; a union logs the root that went
    /// under the other, and the new root too when the class took a value from the joined
    /// one. A rollback truncates the log to its length at the snapshot; a commit keeps it.
    /// The solver's fulfillment wakes the obligations stalled on a logged variable (a stalled
    /// obligation waits on roots: what `probe` gives for an unbound variable).
    ///
    /// Without a snapshot open each variable is logged at most once (a class never becomes
    /// unbound or a root again), so the log holds at most one entry per variable plus what
    /// rolled-back snapshots made.
    pub fn bindings(&self) -> &[VarId] {
        &self.bound
    }

    #[inline(always)]
    fn log_bound(&mut self, table: Table, v: u32) {
        #[cfg(test)]
        if self.plant == Plant::ForgetIntBinding && table == Table::Int {
            return;
        }
        let kind = match table {
            Table::Ty => VarKind::Ty,
            Table::Int => VarKind::Int,
            Table::Float => VarKind::Float,
            Table::Const => VarKind::Const,
        };
        with alloc = self.alloc { self.bound.push(VarId { kind, index: v }); }
    }

    /// How many undo entries are logged: what a write-free read must leave unchanged.
    #[cfg(test)]
    pub(crate) fn undo_len(&self) -> usize {
        self.log.len()
    }

    /// The root of `v`'s class, without writing (any snapshot state).
    #[inline]
    pub(crate) fn root(&self, table: Table, mut v: u32) -> u32 {
        let p = &self.t[table.at()].parent;
        loop {
            let up = p[ix(v)];
            if up == v {
                return v;
            }
            v = up;
        }
    }

    /// The root of `v`'s class; halves the path when no snapshot is open.
    #[inline]
    pub(crate) fn find(&mut self, table: Table, v: u32) -> u32 {
        if self.in_snapshot() {
            return self.root(table, v);
        }
        let p = &mut self.t[table.at()].parent;
        let mut v = v;
        loop {
            let up = p[ix(v)];
            if up == v {
                return v;
            }
            let grand = p[ix(up)];
            p[ix(v)] = grand;
            v = grand;
        }
    }

    /// The value of `v`'s class, if bound.
    #[inline]
    pub(crate) fn value(&self, table: Table, v: u32) -> Option<u32> {
        let r = self.root(table, v);
        let x = self.t[table.at()].value[ix(r)];
        if x == NONE { None } else { Some(x) }
    }

    /// The universe of `v`'s class.
    #[inline]
    pub(crate) fn universe_of(&self, table: Table, v: u32) -> Universe {
        let r = self.root(table, v);
        Universe(self.t[table.at()].universe[ix(r)])
    }

    pub fn region_universe(&self, v: u32) -> Universe {
        Universe(self.re_universe[ix(v)])
    }

    /// Joins two classes (`equate_*_vids_raw`): by rank, keeping the lower universe and
    /// whichever value one of them had. Gives the new root.
    pub(crate) fn union(&mut self, table: Table, a: u32, b: u32) -> u32 {
        let ra = self.find(table, a);
        let rb = self.find(table, b);
        if ra == rb {
            return ra;
        }
        let ti = table.at();
        let (rank_a, rank_b) = (self.t[ti].rank[ix(ra)], self.t[ti].rank[ix(rb)]);
        let (root, child) = if rank_a >= rank_b { (ra, rb) } else { (rb, ra) };
        self.t[ti].parent[ix(child)] = root;
        self.note(table, OP_PARENT, child, child);
        // An unbound root going under another stops being one; a bound one resolves to the
        // same value as before.
        if self.t[ti].value[ix(child)] == NONE {
            self.log_bound(table, child);
        }
        if rank_a == rank_b {
            let was = self.t[ti].rank[ix(root)];
            self.t[ti].rank[ix(root)] = was.saturating_add(1);
            self.note(table, OP_RANK, root, u32::from(was));
        }
        let (u_root, u_child) = (self.t[ti].universe[ix(root)], self.t[ti].universe[ix(child)]);
        if u_child < u_root {
            self.t[ti].universe[ix(root)] = u_child;
            self.note(table, OP_UNIVERSE, root, u_root);
        }
        let (v_root, v_child) = (self.t[ti].value[ix(root)], self.t[ti].value[ix(child)]);
        if v_root == NONE && v_child != NONE {
            self.t[ti].value[ix(root)] = v_child;
            self.note(table, OP_VALUE, root, NONE);
            self.log_bound(table, root);
        }
        root
    }

    /// Binds `v`'s class to `value` (`instantiate_*_var_raw`). The class must be unbound.
    pub(crate) fn bind(&mut self, table: Table, v: u32, value: u32) {
        let r = self.find(table, v);
        let ti = table.at();
        let was = self.t[ti].value[ix(r)];
        debug_assert!(was == NONE, "binding a bound variable");
        self.t[ti].value[ix(r)] = value;
        self.note(table, OP_VALUE, r, was);
        self.log_bound(table, r);
    }

    // ---- snapshots -----------------------------------------------------------------------

    /// Opens a snapshot (`InferCtxtLike::start_snapshot`).
    pub fn snapshot(&mut self) -> VarSnapshot {
        let Some(log) = row(self.log.len()) else { panic!("blaze-ty: the undo log is full (rule 18)") };
        let Some(bound) = row(self.bound.len()) else { panic!("blaze-ty: the binding log is full (rule 18)") };
        if self.owner == 0 {
            // A table can move, and a mark can outlive it. Reserve a unique
            // identity once. No table state is published through this counter.
            static NEXT_OWNER: core::sync::atomic::AtomicUsize = core::sync::atomic::AtomicUsize::new(1);
            let relaxed = core::sync::atomic::Ordering::Relaxed;
            let Ok(owner) = NEXT_OWNER.try_update(relaxed, relaxed, |id| id.checked_add(1)) else {
                panic!("blaze-ty: snapshot owner overflow")
            };
            self.owner = owner;
        }
        let Some(next) = self.generation.checked_add(1) else { panic!("blaze-ty: snapshot generation overflow") };
        self.generation = next;
        let depth = self.open.len();
        with alloc = self.alloc { self.open.push(self.generation); }
        VarSnapshot { log, bound, universe: self.universe, depth, owner: self.owner, generation: self.generation }
    }

    /// Undoes every write since `s` and closes it (`rollback_to`), with every snapshot opened
    /// inside it: a solver unwinding a stop rolls back to its root's snapshot in one step.
    pub fn rollback_to(&mut self, s: VarSnapshot) {
        assert!(s.owner == self.owner, "blaze-ty: rollback with a foreign snapshot");
        assert!(self.open.get(s.depth) == Some(&s.generation), "blaze-ty: rollback to a snapshot already closed");
        while self.log.len() > ix(s.log) {
            let Some(u) = self.log.pop() else { panic!("blaze-ty: missing undo record") };
            if u.op == OP_NEW_REGION {
                self.re_universe.truncate(ix(u.at));
                continue;
            }
            let t = &mut self.t[usize::from(u.table)];
            let at = ix(u.at);
            match u.op {
                OP_NEW => t.truncate(at),
                OP_PARENT => t.parent[at] = u.was,
                OP_RANK => t.rank[at] = small(u.was),
                OP_VALUE => t.value[at] = u.was,
                OP_UNIVERSE => t.universe[at] = u.was,
                _ => panic!("blaze-ty: unknown undo operation"),
            }
        }
        self.bound.truncate(ix(s.bound));
        self.universe = s.universe;
        self.open.truncate(s.depth);
    }

    /// Keeps every write since `s` and closes it.
    pub fn commit(&mut self, s: VarSnapshot) {
        assert!(s.owner == self.owner, "blaze-ty: commit with a foreign snapshot");
        assert!(self.open.last() == Some(&s.generation) && self.open.len() == s.depth + 1, "snapshots commit innermost first");
        self.open.truncate(s.depth);
        if self.open.is_empty() {
            self.log.clear();
        }
    }

    /// Whether a snapshot is open.
    pub fn in_snapshot(&self) -> bool {
        !self.open.is_empty()
    }

    pub(crate) fn bytes(&self) -> usize {
        self.t.iter().map(Uf::bytes).sum::<usize>() + self.re_universe.capacity() * 4
            + self.log.capacity() * 12
            + self.open.capacity() * core::mem::size_of::<u64>()
            + self.bound.capacity() * core::mem::size_of::<VarId>()
    }

    /// Which kinds of variable exist, for a check that every table was rolled back.
    pub(crate) fn counts(&self) -> [usize; 5] {
        let mut c = [0; 5];
        for t in Table::ALL {
            c[t.at()] = self.count(t);
        }
        c[4] = self.re_universe.len();
        c
    }
}

impl Table {
    /// The table of a kind of variable (regions have none).
    pub(crate) const fn of(k: VarKind) -> Option<Table> {
        match k {
            VarKind::Ty => Some(Table::Ty),
            VarKind::Int => Some(Table::Int),
            VarKind::Float => Some(Table::Float),
            VarKind::Const => Some(Table::Const),
            VarKind::Region => None,
        }
    }
}

#[cfg(test)]
#[test]
#[should_panic(expected = "rollback with a foreign snapshot")]
fn rollback_rejects_a_matching_generation_from_another_table() {
    let alloc = blaze_own::testing::heap().alloc();
    let mut a = Vars::new_in(alloc);
    let mut b = Vars::new_in(alloc);
    let foreign = a.snapshot();
    let local = b.snapshot();
    assert_ne!(foreign, local);
    b.create_next_universe();
    b.rollback_to(foreign);
}

#[cfg(test)]
#[test]
#[should_panic(expected = "commit with a foreign snapshot")]
fn commit_rejects_a_matching_generation_from_another_table() {
    let alloc = blaze_own::testing::heap().alloc();
    let mut a = Vars::new_in(alloc);
    let mut b = Vars::new_in(alloc);
    let foreign = a.snapshot();
    let _local = b.snapshot();
    b.commit(foreign);
}

#[cfg(test)]
#[test]
#[should_panic(expected = "rollback to a snapshot already closed")]
fn closed_snapshot_cannot_rewind_a_later_probe_at_the_same_depth() {
    let mut vars = Vars::new_in(blaze_own::testing::heap().alloc());
    let outer = vars.snapshot();
    let stale = vars.snapshot();
    vars.rollback_to(stale);
    let current = vars.snapshot();
    assert_ne!(stale, current);
    vars.create_next_universe();
    vars.rollback_to(stale);
    vars.rollback_to(outer);
}

#[cfg(test)]
#[test]
#[should_panic(expected = "snapshots commit innermost first")]
fn commit_cannot_skip_an_open_snapshot() {
    let mut vars = Vars::new_in(blaze_own::testing::heap().alloc());
    let outer = vars.snapshot();
    let _inner = vars.snapshot();
    vars.commit(outer);
}

#[cfg(test)]
#[test]
#[should_panic(expected = "universe overflow")]
fn fresh_universe_cannot_wrap_to_root() {
    let mut vars = Vars::new_in(blaze_own::testing::heap().alloc());
    vars.universe = Universe(u32::MAX);
    vars.create_next_universe();
}
