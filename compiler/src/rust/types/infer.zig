//! Local terms allocated after a snapshot cannot escape a rollback.
const std = @import("std");
const IdMap = @import("../map.zig").Map;
const ty = @import("ty.zig");
const fold = @import("fold.zig");
const ids = @import("../ids.zig");
const Term = ty.Term;
const query = @import("query.zig");
const ArrayList = std.ArrayList;
pub const Error = ty.Error || error{ TypeMismatch, OccursCheck, UniverseLeak, InferenceOverflow, MissingLocalInterner };

pub fn mismatch(err: anyerror) bool {
    return switch (err) {
        error.TypeMismatch, error.OccursCheck, error.UniverseLeak => true,
        else => false,
    };
}

const Owed = @import("outlives.zig").Owed;
const learned = @import("learned.zig");
const Set = learned.Set;
const Ref = @import("reads.zig").Ref;
const Row = struct { parent: u32, rank: u8 = 0, universe: u32, value: Term };
const Undo = struct { id: u32, old: Row };
pub const Snapshot = struct {
    level: usize,
    vars: usize,
    changes: usize,
    universe: u32,
    owed: usize,
    answers: usize,
    version: Version,
};
/// `at`: the revision of the closures for which it holds. `origin`, here and below: see `reads.origin`.
const LocalForm = struct {
    origin: Ref,
    goal: Term,
    status: Status,
    reads: Set,
    regional: bool,
    inner: bool,
    view: View,
    search: u32 = 0,
    version: u64 = 0,
    at: u64 = 0,
};
const Form = struct { origin: Ref, status: Status, view: View, search: u32 };
/// What an answer depends on beside the goal, the variables and the closures. Null where the environment has variables.
/// The solver that asks says it: one with another environment can search this table while another search runs.
pub const View = struct { env: ?Term = null, cache: ?*const anyopaque = null };
/// Two moments of one search with the same `id` give every variable from before the search the same value.
const Version = struct { id: u64 = 0, linked: bool = false };
/// What the solver found for a goal of the search that runs now. `goal` is the goal with what the
/// answer bound. It holds while its bindings do, so it is undone with them.
const Status = enum { yes, no, ambiguous };
pub const Answer = struct {
    origin: Ref,
    key: Term,
    goal: Term,
    failed: ?Term,
    status: Status,
    regional: bool,
    reads: Set,
    bindings: usize = 0,
    search: u32 = 0,
};
/// `goal` without variables, and in `debts` what its proof owes.
const Proof = struct { origin: Ref, goal: Term, regional: bool, from: usize, len: usize, search: u32 };

pub const Table = struct {
    a: std.mem.Allocator,
    ts: ty.Types,
    obligations: ArrayList(@import("relate.zig").Deferred) = .empty,
    bounds: @import("solve/bounds.zig").Cache = .{},
    owed: ArrayList(Owed) = .empty,
    answers: ArrayList(Answer) = .empty,
    /// The place in `answers`, which is another goal's once an answer was undone.
    answered: IdMap(Term, u32) = .empty,
    /// The goals whose answer bound nothing, by their form with variables numbered in order. No
    /// binding can change that, so a trial that is undone leaves them, and they hold for the whole body.
    forms: IdMap(Term, Form) = .empty,
    /// The same for goals that asked about a closure of this body, or whose answer gave a variable its value.
    /// Such a signature holds variables from before the search, so the key keeps those as they are, and the
    /// answer stands for one `version`. `goal` is the key with what the answer bound.
    local_forms: IdMap(Term, LocalForm) = .empty,
    /// Those that hold for as long as the closures that they read learn nothing. Each goal about a nest of
    /// adapters asks for all of it, and until the types are known no answer is final.
    lasting: IdMap(Term, LocalForm) = .empty,
    /// The proofs that owe something. They say nothing of a variable, so a trial that is undone leaves
    /// them too. An impl is tried and then applied: without these, each type around another doubles the work.
    proofs: IdMap(Term, Proof) = .empty,
    debts: ArrayList(Owed) = .empty,
    searches: u32 = 0,
    /// The first variable of the search that runs now.
    base: u32 = 0,
    version: Version = .{},
    versions: u64 = 0,
    /// The version in which no trial can take back the value of an older variable, or 0.
    committed: u64 = 0,
    /// Whether no trial surrounds the search. Else the ids of variables that are older than it are given out again.
    rooted: bool = false,
    /// The variables that a closure's signature or captures wait for, with the closures.
    watched: IdMap(u32, Set) = .empty,
    learned: learned.Learned = .{},
    /// Position in `journal`.
    caught: usize = 0,
    closures: IdMap(ids.Def, query.Callable) = .empty,
    /// The coroutines of this body.
    coroutines: IdMap(ids.Def, query.Coroutine) = .empty,
    loops: @import("members.zig").Loops = .{},
    /// The terms compared here lost their regions, as in a body. A declared
    /// `'static` then compares as erased, and whoever relies on it owes it.
    erased: bool = false,
    /// The crate whose source is checked. An impl that it cannot see settles nothing there. Null when
    /// instances from every crate meet, as in codegen.
    home: ?ids.Crate,
    /// For coherence: a crate that nobody knows yet can still add an impl.
    intercrate: bool = false,
    universe: u32 = 0,
    rows: std.MultiArrayList(Row) = .empty,
    log: ArrayList(Undo) = .empty,
    level: usize = 0,
    /// Every variable whose row changed for good, oldest first. A reader keeps
    /// its own position, so nested bodies that share the table miss nothing.
    journal: ArrayList(u32) = .empty,

    pub fn init(a: std.mem.Allocator, ts: ty.Types, home: ?ids.Crate) Table {
        return .{ .a = a, .ts = ts, .home = home };
    }

    /// For code generation, where no term keeps its regions.
    pub fn codegen(a: std.mem.Allocator, ts: ty.Types) Table {
        return .{ .a = a, .ts = ts, .erased = true, .home = null };
    }

    pub fn deinit(self: *Table) void {
        self.obligations.deinit(self.a);
        self.bounds.deinit(self.a);
        self.owed.deinit(self.a);
        self.answers.deinit(self.a);
        self.answered.deinit(self.a);
        self.forms.deinit(self.a);
        self.local_forms.deinit(self.a);
        self.lasting.deinit(self.a);
        self.watched.deinit(self.a);
        self.learned.deinit(self.a);
        self.proofs.deinit(self.a);
        self.debts.deinit(self.a);
        self.closures.deinit(self.a);
        self.coroutines.deinit(self.a);
        self.loops.items.deinit(self.a);
        self.rows.deinit(self.a);
        self.log.deinit(self.a);
        self.journal.deinit(self.a);
        self.* = undefined;
    }

    pub fn snapshot(self: *Table) Snapshot {
        self.level += 1;
        return .{
            .level = self.level,
            .vars = self.rows.len,
            .changes = self.log.items.len,
            .universe = self.universe,
            .owed = self.owed.items.len,
            .answers = self.answers.items.len,
            .version = self.version,
        };
    }

    pub fn rollback(self: *Table, s: Snapshot) void {
        std.debug.assert(self.level == s.level);
        while (self.log.items.len > s.changes) {
            const u = self.log.pop().?;
            self.rows.set(u.id, u.old);
        }
        self.rows.shrinkRetainingCapacity(s.vars);
        self.universe = s.universe;
        self.version = s.version;
        self.owed.shrinkRetainingCapacity(s.owed);
        self.answers.shrinkRetainingCapacity(s.answers);
        self.level -= 1;
    }

    /// Forgets the answers that hold for one search.
    pub fn newSearch(self: *Table) !void {
        self.searches +%= 1;
        self.base = @intCast(self.rows.len);
        self.moved(false);
        self.version.linked = false;
        self.committed = if (self.log.items.len == 0) self.version.id else 0;
        self.rooted = self.level == 0;
        try self.catchUp();
        if (!self.rooted) return;
        self.answers.clearRetainingCapacity();
        self.local_forms.clearRetainingCapacity();
        self.answered.clearRetainingCapacity();
        self.proofs.clearRetainingCapacity();
        self.debts.clearRetainingCapacity();
    }

    pub fn setClosure(self: *Table, d: ids.Def, own: query.Callable) !void {
        try self.closures.put(self.a, d, own);
        try self.watch(try self.learned.only(self.a, d), &.{ own.signature.sig, own.signature.bound, own.captures });
    }

    pub fn setCoroutine(self: *Table, d: ids.Def, own: query.Coroutine) !void {
        try self.coroutines.put(self.a, d, own);
        try self.watch(try self.learned.only(self.a, d), &.{ own.resume_ty, own.yield_ty, own.output });
    }

    /// The closures of `set` changed, and next do when a variable of `terms` does.
    fn watch(self: *Table, set: Set, terms: []const Term) !void {
        // Else it would wait for the variables of a trial.
        std.debug.assert(self.log.items.len == 0);
        self.learned.change(set);
        var walk: Watch = .{ .table = self, .set = set };
        defer walk.seen.deinit(self.a);
        for (terms) |t| _ = try walk.visit(try self.resolve(t));
    }

    const Watch = struct {
        table: *Table,
        set: Set,
        seen: IdMap(Term, void) = .empty,

        pub fn visit(w: *Watch, t: Term) anyerror!Term {
            const self = w.table;
            if (!t.isLocal() or (try w.seen.getOrPut(self.a, t)).found_existing) return t;
            if (self.root(t)) |id| {
                const entry = try self.watched.getOrPutValue(self.a, id, .none);
                entry.value_ptr.* = try self.learned.join(self.a, entry.value_ptr.*, w.set);
                return t;
            }
            return fold.mapChildren(self.ts, t, w);
        }
    };

    /// How many variables decide `t`.
    pub fn unknowns(self: *Table, t: Term) !usize {
        var walk: Unknowns = .{ .table = self };
        defer walk.seen.deinit(self.a);
        _ = try walk.visit(try self.resolve(t));
        return walk.count;
    }

    const Unknowns = struct {
        table: *Table,
        count: usize = 0,
        seen: IdMap(Term, void) = .empty,

        pub fn visit(w: *Unknowns, t: Term) anyerror!Term {
            if (!t.isLocal() or (try w.seen.getOrPut(w.table.a, t)).found_existing) return t;
            if (w.table.root(t) == null) return fold.mapChildren(w.table.ts, t, w);
            w.count += 1;
            return t;
        }
    };

    /// Reads what the closures learned.
    fn catchUp(self: *Table) !void {
        if (self.log.items.len != 0) return;
        while (self.caught < self.journal.items.len) {
            const id = self.journal.items[self.caught];
            self.caught += 1;
            const entry = self.watched.fetchRemove(id) orelse continue;
            const parents = self.rows.items(.parent);
            var at = id;
            while (parents[at] != at) at = parents[at];
            try self.watch(entry.value, &.{self.rows.items(.value)[at]});
        }
    }

    /// Takes the variables from `born` on out of what the journal says since `from`.
    pub fn forget(self: *Table, from: usize, born: usize) !void {
        try self.catchUp();
        var kept = from;
        for (self.journal.items[from..]) |id| {
            if (id < born) {
                self.journal.items[kept] = id;
                kept += 1;
            }
        }
        self.journal.shrinkRetainingCapacity(kept);
        self.caught = kept;
    }

    /// A variable from before the search changed. `linked` if its value names a newer one, whose changes then count
    /// too.
    fn moved(self: *Table, linked: bool) void {
        self.versions += 1;
        self.version = .{ .id = self.versions, .linked = self.version.linked or linked };
    }

    /// An open goal's answer can change with any binding, and so stands only where none was added.
    pub fn answer(self: *const Table, key: Term) ?Answer {
        const at = self.answered.get(key) orelse return null;
        if (at >= self.answers.items.len) return null;
        const found = self.answers.items[at];
        if (found.key != key or found.search != self.searches) return null;
        return if (found.status == .yes or found.bindings == self.log.items.len) found else null;
    }

    pub fn form(self: *const Table, key: Term, view: View) ?Form {
        const found = self.forms.get(key) orelse return null;
        return if (found.search == self.searches or view.env != null and std.meta.eql(view, found.view))
            found
        else
            null;
    }

    pub fn rememberForm(self: *Table, key: Term, status: Status, view: View, origin: Ref) !void {
        try self.forms.put(self.a, key, .{ .origin = origin, .status = status, .view = view, .search = self.searches });
    }

    pub fn localForm(self: *Table, key: Term, view: View) ?LocalForm {
        if (self.local_forms.get(key)) |found| {
            if (found.search == self.searches and found.version == self.version.id) return found;
        }
        const found = self.lasting.get(key) orelse return null;
        if (!std.meta.eql(view, found.view)) return null;
        if (found.reads != .none and self.version.id != self.committed) return null;
        return if (self.learned.since(found.reads, found.at)) null else found;
    }

    pub fn rememberLocalForm(self: *Table, key: Term, found: LocalForm) !void {
        var kept = found;
        kept.search = self.searches;
        kept.version = self.version.id;
        kept.at = self.learned.revision;
        const lasts = found.view.env != null and
            self.rooted and
            found.reads != .unknown and
            (found.reads == .none or self.version.id == self.committed);
        try (if (lasts) &self.lasting else &self.local_forms).put(self.a, key, kept);
    }

    pub fn proof(self: *const Table, key: Term) ?Proof {
        const found = self.proofs.get(key) orelse return null;
        return if (found.search == self.searches) found else null;
    }

    /// Owes again what `found` does.
    pub fn oweAgain(self: *Table, found: Proof) !void {
        try self.owed.ensureUnusedCapacity(self.a, found.len);
        self.owed.appendSliceAssumeCapacity(self.debts.items[found.from..][0..found.len]);
    }

    /// Keeps a proof that owes what is in `owed` from `from` on, each once. False if a variable is left in it.
    pub fn rememberProof(self: *Table, key: Term, goal: Term, regional: bool, from: usize, origin: Ref) !bool {
        if (key.isLocal() or goal.isLocal()) return false;
        var distinct: std.array_hash_map.Auto(Owed, void) = .empty;
        defer distinct.deinit(self.a);
        for (self.owed.items[from..]) |o| {
            var x = o;
            x.args = try self.resolve(o.args);
            x.subject = try self.resolve(o.subject);
            if (x.args.isLocal() or x.subject.isLocal() or x.need == .goal and x.need.goal.isLocal()) return false;
            try distinct.put(self.a, x, {});
        }
        const start = self.debts.items.len;
        try self.debts.appendSlice(self.a, distinct.keys());
        try self.proofs.put(self.a, key, .{
            .origin = origin,
            .goal = goal,
            .regional = regional,
            .from = start,
            .len = distinct.count(),
            .search = self.searches,
        });
        return true;
    }

    pub fn remember(self: *Table, found: Answer) !void {
        var kept = found;
        kept.bindings = self.log.items.len;
        kept.search = self.searches;
        try self.answered.put(self.a, found.key, @intCast(self.answers.items.len));
        try self.answers.append(self.a, kept);
    }

    pub fn commit(self: *Table, s: Snapshot) void {
        std.debug.assert(self.level == s.level);
        self.level -= 1;
        if (self.level != 0) return;
        // `write` reserved the room.
        for (self.log.items) |u| self.journal.appendAssumeCapacity(u.id);
        self.log.clearRetainingCapacity();
    }

    pub fn enter(self: *Table) Error!u32 {
        if (self.universe == std.math.maxInt(u32)) return error.InferenceOverflow;
        self.universe += 1;
        return self.universe;
    }

    pub fn fresh(self: *Table, sort: ty.Sort, kind: ty.InferKind) Error!Term {
        const id = std.math.cast(u32, self.rows.len) orelse return error.InferenceOverflow;
        if (sort != .ty and kind != .general) return error.TypeMismatch;
        if (self.ts.local == null) return error.MissingLocalInterner;
        const t = try self.ts.make(switch (sort) {
            .ty => .{ .infer = .{ .kind = kind, .id = id } },
            .region => .{ .re_infer = .{ .id = id } },
            .const_ => .{ .ct_infer = .{ .id = id } },
        });
        try self.rows.append(self.a, .{ .parent = id, .value = t, .universe = self.universe });
        return t;
    }

    fn write(self: *Table, id: u32, row: Row) Error!void {
        try self.journal.ensureUnusedCapacity(self.a, self.log.items.len + 1);
        if (self.level != 0) {
            try self.log.append(self.a, .{ .id = id, .old = self.rows.get(id) });
        } else {
            self.journal.appendAssumeCapacity(id);
        }
        self.rows.set(id, row);
    }

    // Rank bounds the walk even across rollbacks. Path compression
    // would require undo entries for ordinary reads in probes.
    pub fn root(self: *const Table, t: Term) ?u32 {
        if (!t.isLocal()) return null;
        var id = self.ts.variable(t) orelse return null;
        const parents = self.rows.items(.parent);
        while (parents[id] != id) id = parents[id];
        return id;
    }

    pub fn shallow(self: *const Table, t: Term) Term {
        const id = self.root(t) orelse return t;
        return self.rows.items(.value)[id];
    }

    pub fn universeOf(self: *const Table, t: Term) u32 {
        return self.rows.items(.universe)[self.root(t).?];
    }

    pub fn resolve(self: *Table, t: Term) Error!Term {
        if (!t.isLocal()) return t;
        var walk: Walk = .{ .table = self };
        defer walk.memo.deinit(self.a);
        return walk.visit(t);
    }

    /// What the flags of `resolve(t)` say, without making it.
    pub fn holds(self: *Table, t: Term) Error!Holds {
        var walk: Holding = .{ .table = self };
        defer walk.seen.deinit(self.a);
        try walk.visit(t, 0);
        return walk.found;
    }

    pub fn bind(self: *Table, variable: Term, term: Term) Error!void {
        const x = self.shallow(variable);
        const y = self.shallow(term);
        if (x == y) return;
        const left = self.root(x);
        const right = self.root(y);
        if (left == null and right == null) return error.TypeMismatch;
        const id = left orelse right.?;
        const v = if (left == null) y else x;
        const other = if (left == null) x else y;
        const from = self.ts.get(v);
        const to = self.ts.get(other);
        if (sortOf(from) != sortOf(to)) return error.TypeMismatch;
        const s = self.snapshot();
        errdefer self.rollback(s);
        if (left != null and right != null) {
            // The tightest numeric constraint stays, else the older variable: a question whose variables
            // only met newer ones resolves to itself, which is how a caller sees that nothing narrowed it.
            var chosen = if (variableId(from) <= variableId(to)) v else other;
            if (from == .infer and to == .infer and from.infer.kind != to.infer.kind) {
                if (from.infer.kind != .general and to.infer.kind != .general) return error.TypeMismatch;
                chosen = if (from.infer.kind == .general) other else v;
            }
            const old = @min(variableId(from), variableId(to));
            const both = @max(variableId(from), variableId(to)) < self.base;
            const rows = self.rows.items(.universe);
            const lowered = rows[id] != rows[right.?];
            const newer = variableId(self.ts.get(chosen)) >= self.base;
            if (self.version.linked or both or old < self.base and (lowered or newer)) self.moved(newer);
            try self.join(id, right.?, chosen);
        } else {
            if (from == .infer and !accepts(from.infer.kind, to)) return error.TypeMismatch;
            var row = self.rows.get(id);
            const flags = self.ts.flags(other);
            if (flags.outer != 0) return error.UniverseLeak;
            if (flags.has_infer or flags.has_placeholder) {
                var walk: Walk = .{ .table = self, .needle = id, .ceiling = row.universe };
                defer walk.memo.deinit(self.a);
                _ = try walk.visit(other);
            }
            row.value = other;
            if (self.version.linked or variableId(from) < self.base) self.moved(flags.has_infer);
            try self.write(id, row);
        }
        self.commit(s);
    }

    fn join(self: *Table, x: u32, y: u32, chosen: Term) Error!void {
        var a = self.rows.get(x);
        var b = self.rows.get(y);
        if (a.rank < b.rank) return self.join(y, x, chosen);
        b.parent = x;
        a.rank += @intFromBool(a.rank == b.rank);
        a.universe = @min(a.universe, b.universe);
        a.value = chosen;
        try self.write(y, b);
        try self.write(x, a);
    }
};

fn variableId(k: ty.Kind) u32 {
    return switch (k) {
        inline .infer, .ct_infer, .re_infer => |v| v.id,
        else => unreachable,
    };
}

fn sortOf(k: ty.Kind) ?ty.Sort {
    return switch (k) {
        .re_static, .re_erased, .re_param, .re_bound, .re_placeholder, .re_infer => .region,
        .ct_param, .ct_int, .ct_tree, .ct_str, .ct_unevaluated, .ct_infer => .const_,
        .list,
        .sig,
        .is_trait,
        .is_projection,
        .outlives_region,
        .outlives_ty,
        .const_has_type,
        .each_field,
        .const_holds,
        .exists_trait,
        .exists_projection,
        .exists_auto,
        => null,
        else => .ty,
    };
}

pub fn accepts(kind: ty.InferKind, to: ty.Kind) bool {
    if (kind == .general or to == .err) return true;
    if (to == .arbitrary_int) return kind == .int;
    if (to != .prim) return false;
    return switch (to.prim) {
        .bool, .char, .never, .str => false,
        .f16, .f32, .f64, .f128 => kind == .float,
        else => kind == .int,
    };
}

// Both walks follow bindings. The occurs check lowers younger roots so
// later assignments cannot smuggle placeholders through a compound type.
pub const Holds = packed struct { has_infer: bool = false, has_alias: bool = false };
const Holding = struct {
    table: *Table,
    found: Holds = .{},
    // Types share parts, so each part is read once. Most have few.
    few: [8]Term = undefined,
    used: usize = 0,
    seen: IdMap(Term, void) = .empty,

    fn visit(self: *Holding, t: Term, depth: u32) Error!void {
        const tab = self.table;
        const w = tab.ts.words(t);
        const f: ty.Flags = .of(w[0]);
        self.found.has_alias = self.found.has_alias or f.has_alias;
        if (!t.isLocal() or (self.found.has_infer and self.found.has_alias)) return;
        if (depth >= 192) return error.InferenceOverflow;
        if (tab.root(t)) |id| {
            const value = tab.rows.items(.value)[id];
            if (tab.root(value) == null) return self.visit(value, depth + 1);
            self.found.has_infer = true;
            return;
        }
        if (std.mem.indexOfScalar(Term, self.few[0..self.used], t) != null) return;
        if (self.used < self.few.len) {
            self.few[self.used] = t;
            self.used += 1;
        } else if ((try self.seen.getOrPut(tab.a, t)).found_existing) return;
        var places: ty.Places = .of(w);
        while (places.next()) |at| {
            const child = ty.named(w[at]);
            // What the parts say without a variable, the flags of the whole did.
            if (child.isLocal()) try self.visit(child, depth + 1);
        }
    }
};

const Walk = struct {
    table: *Table,
    needle: ?u32 = null,
    ceiling: u32 = 0,
    depth: u32 = 0,
    // Most probes visit only a list and its immediate children.
    keys: [8]Term = undefined,
    values: [8]Term = undefined,
    used: usize = 0,
    memo: IdMap(Term, Term) = .empty,

    pub inline fn skips(self: *const Walk, t: Term) bool {
        return !t.isLocal() and self.needle == null;
    }

    pub fn visit(self: *Walk, t: Term) Error!Term {
        const tab = self.table;
        if (!t.isLocal() and (self.needle == null or !tab.ts.flags(t).has_placeholder)) return t;
        for (self.keys[0..self.used], 0..) |key, i| {
            if (key == t) return self.values[i];
        }
        if (self.memo.get(t)) |hit| return hit;
        if (self.depth >= 192) return error.InferenceOverflow;
        self.depth += 1;
        defer self.depth -= 1;
        if (tab.root(t)) |id| {
            if (self.needle == id) return error.OccursCheck;
            var row = tab.rows.get(id);
            if (tab.root(row.value) == null) {
                const value = try self.visit(row.value);
                return if (self.needle == null) value else t;
            }
            if (self.needle != null and row.universe > self.ceiling) {
                row.universe = self.ceiling;
                try tab.write(id, row);
            }
            return if (self.needle == null) row.value else t;
        }
        if (self.needle != null) switch (tab.ts.get(t)) {
            inline .placeholder, .re_placeholder => |p| {
                if (p.universe > self.ceiling) return error.UniverseLeak;
                return t;
            },
            else => {},
        };
        const result = try fold.mapChildren(tab.ts, t, self);
        if (self.used < self.keys.len) {
            self.keys[self.used] = t;
            self.values[self.used] = result;
            self.used += 1;
        } else try self.memo.put(tab.a, t, result);
        return result;
    }
};

test "rust.types inference nested probes, numeric constraints and universes" {
    const t = std.testing;
    const global = try t.allocator.create(ty.Global);
    defer t.allocator.destroy(global);
    try global.init(t.allocator);
    defer global.deinit();
    const local = try t.allocator.create(ty.Types.Local);
    defer t.allocator.destroy(local);
    try local.init(t.allocator);
    defer local.deinit();
    const ts: ty.Types = .{ .global = global, .local = local };
    var tab = Table.init(t.allocator, ts, null);
    defer tab.deinit();

    const x = try tab.fresh(.ty, .general);
    const y = try tab.fresh(.ty, .general);
    const int = try tab.fresh(.ty, .int);
    const float = try tab.fresh(.ty, .float);
    const outer = tab.snapshot();
    try tab.bind(x, y);
    try tab.bind(x, int);
    try t.expectEqual(int, tab.shallow(y));
    try t.expectError(error.TypeMismatch, tab.bind(x, float));
    try t.expectError(error.TypeMismatch, tab.bind(y, .bool));
    const inner = tab.snapshot();
    try tab.bind(y, .i32);
    try tab.bind(float, .prim(.f64));
    tab.commit(inner);
    try t.expectEqual(Term.i32, try tab.resolve(int));
    tab.rollback(outer);
    for ([_]Term{ x, y, int, float }) |v| try t.expectEqual(v, tab.shallow(v));
    const signed24 = try ts.make(.{ .arbitrary_int = .{ .value = .{ .bits = 24, .signed = true } } });
    try t.expectError(error.TypeMismatch, tab.bind(float, signed24));
    try t.expectEqual(0, tab.journal.items.len);
    try tab.bind(int, signed24);
    try t.expectEqualSlices(u32, &.{tab.root(int).?}, tab.journal.items);
    try t.expectEqual(signed24, try tab.resolve(int));

    const region = try tab.fresh(.region, .general);
    const len = try tab.fresh(.const_, .general);
    const array = try ts.make(.{ .array = .{ .elem = x, .len = len } });
    const ref = try ts.make(.{ .ref = .{ .ty = y, .mutability = .not, .region = region } });
    const probe = tab.snapshot();
    try tab.bind(y, array);
    try t.expectError(error.OccursCheck, tab.bind(x, ref));
    try t.expectError(error.TypeMismatch, tab.bind(len, region));
    try tab.bind(region, .re_static);
    try tab.bind(x, .bool);
    const n = try ts.make(.{ .ct_int = .{ .ty = .usize, .w0 = 9, .w1 = 0, .w2 = 0, .w3 = 0 } });
    try tab.bind(len, n);
    const concrete = try tab.resolve(ref);
    try t.expect(!concrete.isLocal());
    const r = ts.get(concrete).ref;
    try t.expectEqual(Term.re_static, r.region);
    try t.expectEqual(n, ts.field(r.ty, .array, .len));
    try t.expectEqual(Term.bool, ts.field(r.ty, .array, .elem));
    tab.rollback(probe);

    const binder = tab.snapshot();
    const u = try tab.enter();
    const late = try tab.fresh(.region, .general);
    const ph = try ts.make(.{ .re_placeholder = .{ .universe = u, .index = 0 } });
    try t.expectError(error.UniverseLeak, tab.bind(region, ph));
    const compound = try ts.make(.{ .ref = .{ .ty = .bool, .mutability = .not, .region = late } });
    const narrow = tab.snapshot();
    try tab.bind(x, compound);
    try t.expectError(error.UniverseLeak, tab.bind(late, ph));
    tab.rollback(narrow);
    try tab.bind(late, ph);
    try t.expectError(error.UniverseLeak, tab.bind(x, compound));
    tab.rollback(binder);
    try t.expectEqual(0, tab.universe);
    try t.expectEqual(x, tab.shallow(x));
}
