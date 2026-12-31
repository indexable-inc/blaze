//! Share Cache only within one immutable query session.
const std = @import("std");
const IdMap = @import("../../map.zig").Map;
const ty = @import("../ty.zig");
const Def = @import("../../ids.zig").Def;
const query = @import("../query.zig");
const infer = @import("../infer.zig");
const Set = @import("../learned.zig").Set;
const fold = @import("../fold.zig");
const relate = @import("../relate.zig");
const match = @import("../match.zig");
const outlives = @import("../outlives.zig");
const eq = relate.eq;
const bounds = @import("bounds.zig");
const builtin = @import("builtin.zig");
const specialize = @import("specialize.zig");
const orphan = @import("orphan.zig");
pub const constItem = builtin.constItem;
const integer = @import("integer.zig");
const recursion = @import("../../recursion.zig");
const nesting = @import("../../nesting.zig");
const recording = @import("../reads.zig");
const Reads = recording.Reads;
const Ref = recording.Ref;
const Term = ty.Term;
const Arg = ty.Arg;
const ArrayList = std.ArrayList;
const atomic = std.atomic;
pub const Status = enum { yes, no, ambiguous, overflow };
pub const Result = struct { status: Status, failed: ?Term = null, field: ?Def = null };
pub const yes: Result = .{ .status = .yes };
pub const ambiguous: Result = .{ .status = .ambiguous };

pub fn no(t: Term) Result {
    return .{ .status = .no, .failed = t };
}

pub fn overflow(t: Term) Result {
    return .{ .status = .overflow, .failed = t };
}

/// In a cache key: the answer ignored a lifetime.
const regional_bit: u64 = 1 << 60;
// A contended slot is a miss. Never hold it across a recursive query.
const Normal = struct {
    busy: atomic.Value(bool) = .init(false),
    key: u64 = 0,
    value: Term = .err,

    fn get(slot: *Normal, key: u64) ?struct { value: Term, regional: bool } {
        if (slot.busy.cmpxchgStrong(false, true, .acquire, .monotonic) != null) return null;
        defer slot.busy.store(false, .release);
        return if (slot.key & ~regional_bit == key)
            .{ .value = slot.value, .regional = slot.key & regional_bit != 0 }
        else
            null;
    }

    fn put(slot: *Normal, key: u64, value: Term) void {
        if (slot.busy.cmpxchgStrong(false, true, .acquire, .monotonic) != null) return;
        defer slot.busy.store(false, .release);
        slot.key = key;
        slot.value = value;
    }
};
/// Which impl a goal without variables selects.
const Pick = struct {
    // Source checks and codegen share these slots. The same erased goal may
    // name a downstream impl that an upstream crate cannot see.
    const Key = packed struct(u128) {
        args: u30,
        env: u30,
        trait: Def,
        home: u32,
        scoped: bool,
        erased: bool,
        intercrate: bool,
        reserved: u1 = 0,
    };
    /// `ignores`: finding it ignored a lifetime. `owes`: it left a debt, which has no room here.
    const Answer = struct { inst: ?Instance, ignores: bool, owes: bool };
    const Table = Memo(u128, Answer, 10, undefined);
};
/// How each nominal type uses its parameters, two bits each.
pub const Variance = Memo(u32, u64, 9, 0);

// Multiply by the golden ratio at the key width and keep the high bits.
fn cacheIndex(key: anytype, shift: u6) usize {
    if (@TypeOf(key) == u128) return cacheIndex(@as(u64, @truncate(key ^ (key >> 64))), shift);
    const multiplier: @TypeOf(key) = 0x9e3779b97f4a7c15 >> (64 - @bitSizeOf(@TypeOf(key)));
    return (key *% multiplier) >> @intCast(shift);
}

/// The last answers to questions that a number names.
fn Memo(comptime K: type, comptime V: type, comptime bits: comptime_int, comptime empty: V) type {
    return struct {
        const S = @This();
        pub const Row = V;
        pub const len = 1 << bits;
        const Slot = struct { busy: atomic.Value(bool) = .init(false), key: K = std.math.maxInt(K), value: V = empty };
        slots: [len]Slot = @splat(.{}),

        pub fn at(key: K) usize {
            return cacheIndex(key, @min(64, @bitSizeOf(K)) - bits);
        }

        fn take(m: *S, key: K) ?*Slot {
            const slot = &m.slots[at(key)];
            return if (slot.busy.cmpxchgStrong(false, true, .acquire, .monotonic) == null) slot else null;
        }

        pub fn get(m: *S, key: K) ?V {
            const slot = m.take(key) orelse return null;
            defer slot.busy.store(false, .release);
            return if (slot.key == key) slot.value else null;
        }

        pub fn put(m: *S, key: K, value: V) void {
            const slot = m.take(key) orelse return;
            defer slot.busy.store(false, .release);
            slot.key = key;
            slot.value = value;
        }
    };
}

/// Whether one impl specializes another, by the pair.
const Orders = Memo(u64, bool, 8, undefined);
/// What a value of a nominal type without parameters owes: see `flow/build/facts.zig`.
pub const Ends = Memo(u64, struct {
    copy: bool,
    /// Its proof as `Copy` ignored a lifetime.
    guarded: bool = false,
    drop: bool = false,
    destructor: bool = false,
    /// Of a struct whose fields may end one by one.
    fields: ?Term = null,
}, 10, undefined);
/// Room for the answers of a solver that lives as long as a crate. A program made of nested closures asks for
/// tens of thousands of them again and again, and in a small table they evict each other.
pub const Wide = struct {
    const form_bits = 15;
    const slot_bits = 16;
    forms: [1 << form_bits]Normal,
    slots: [1 << slot_bits]atomic.Value(u64),

    pub fn create(a: std.mem.Allocator) error{OutOfMemory}!*Wide {
        const w = try a.create(Wide);
        @memset(&w.forms, .{});
        @memset(&w.slots, .init(0));
        return w;
    }
};
/// Beside each slot of a `Cache` what the answer in it was made from: whoever takes the answer has read that too.
pub const Sources = struct {
    slots: []Ref,
    forms: []Ref,
    variance: [Variance.len]Ref,
    reach: [Variance.len]Ref,
    orders: [Orders.len]Ref,
    ends: [Ends.len]Ref,
    picks: [Pick.Table.len]Ref,

    comptime {
        for (Cache.keeps.recorded) |name| {
            if (!@hasField(Sources, name) and !std.mem.eql(u8, name, "wide")) {
                @compileError("the table '" ++
                    name ++
                    "' of Cache needs a field of that name in Sources, and met() and made()");
            }
        }
    }

    pub fn create(a: std.mem.Allocator, size: enum { small, wide }) error{OutOfMemory}!*Sources {
        const s = try a.create(Sources);
        s.slots = try a.alloc(Ref, if (size == .wide) 1 << Wide.slot_bits else 1 << Cache.slot_bits);
        s.forms = try a.alloc(Ref, if (size == .wide) 1 << Wide.form_bits else 1 << Cache.form_bits);
        inline for (.{ s.slots, s.forms, &s.variance, &s.reach, &s.orders, &s.ends, &s.picks }) |list| {
            @memset(list, .faulty);
        }
        return s;
    }
};
/// One answer that is being made for a `Cache`. Without `Sources` it does nothing.
pub const Making = struct {
    reads: ?*Reads,

    pub fn start(q: anytype, cache: *const Cache) Making {
        const r = if (cache.sources != null) recording.from(q) else null;
        if (r) |x| x.open();
        return .{ .reads = r };
    }

    /// The question around this one depends on all that this one read.
    pub fn end(m: Making) void {
        if (m.reads) |r| r.touch(r.close());
    }
};
/// Its answers hold for one view of opaque types, so what looks through them has its own.
pub const Cache = struct {
    const slot_bits = 12;
    const form_bits = 10;
    pub const keeps: recording.Keeps = .{
        // `wide` has the places of `slots` and `forms`.
        .recorded = &.{ "variance", "reach", "orders", "ends", "picks", "forms", "slots", "wide" },
        .nothing = &.{ "reveal", "proved", "normalizations", "evaluations", "proofs", "settled", "sources" },
    };
    comptime {
        keeps.names(Cache);
    }
    /// Gives the value of an opaque type, erased. Null where its bounds are all that anyone may know.
    reveal: ?struct { context: *anyopaque, run: *const fn (*anyopaque, Term) anyerror!Term } = null,
    /// For the same body once it is proved: the cache that looks through opaque types.
    proved: ?*Cache = null,
    variance: Variance = .{},
    /// See `flow/check/reach.zig`.
    reach: Variance = .{},
    orders: Orders = .{},
    ends: Ends = .{},
    picks: Pick.Table = .{},
    normalizations: if (@import("builtin").is_test)
        atomic.Value(usize)
    else
        void = if (@import("builtin").is_test) .init(0) else {},
    forms: [1 << form_bits]Normal = @splat(.{}),
    evaluations: if (@import("builtin").is_test)
        atomic.Value(usize)
    else
        void = if (@import("builtin").is_test) .init(0) else {},
    /// Goals of any depth whose answer was not known yet.
    proofs: if (@import("builtin").is_test)
        atomic.Value(usize)
    else
        void = if (@import("builtin").is_test) .init(0) else {},
    /// How often a body tried one of its goals.
    settled: if (@import("builtin").is_test)
        atomic.Value(usize)
    else
        void = if (@import("builtin").is_test) .init(0) else {},
    slots: [1 << slot_bits]atomic.Value(u64) = @splat(.init(0)),
    /// Set before the first question by an owner that keeps the cache. The small tables are for one that does not.
    wide: ?*Wide = null,
    /// What each answer was made from, where a check keeps that and the cache outlives one of its questions.
    sources: ?*Sources = null,

    fn slotAt(c: *const Cache, k: u64) usize {
        return cacheIndex(k, if (c.wide != null) 64 - Wide.slot_bits else 64 - slot_bits);
    }

    fn formAt(c: *const Cache, k: u64) usize {
        return cacheIndex(k, if (c.wide != null) 64 - Wide.form_bits else 64 - form_bits);
    }

    fn slot(c: *Cache, k: u64) *atomic.Value(u64) {
        return if (c.wide) |w| &w.slots[c.slotAt(k)] else &c.slots[c.slotAt(k)];
    }

    fn form(c: *Cache, k: u64) *Normal {
        return if (c.wide) |w| &w.forms[c.formAt(k)] else &c.forms[c.formAt(k)];
    }

    /// The answer in this place is what the question in the making takes.
    pub fn met(c: *const Cache, q: anytype, comptime table: std.meta.FieldEnum(Sources), at: usize) void {
        const s = c.sources orelse return;
        if (recording.from(q)) |r| r.touch(@field(s, @tagName(table))[at]);
    }

    /// The answer in this place comes from what the innermost `Making` reads.
    pub fn made(c: *const Cache, q: anytype, comptime table: std.meta.FieldEnum(Sources), at: usize) void {
        const s = c.sources orelse return;
        if (recording.from(q)) |r| @field(s, @tagName(table))[at] = r.here();
    }
};

fn replaceType(ts: ty.Types, args: Term, from: Term, to: Term) !Term {
    const old = ts.items(args);
    var small: [16]Arg = undefined;
    const new = if (old.len <= small.len) small[0..old.len] else try ts.allocator().alloc(Arg, old.len);
    defer if (old.len > small.len) ts.allocator().free(new);
    for (old, new) |arg, *out| out.* = if (arg.sort == .ty and arg.term() == from) .of(.ty, to) else arg;
    return ts.list(new);
}

pub fn concat(ts: ty.Types, a: []const Arg, b: []const Arg) !Term {
    var small: [16]Arg = undefined;
    const n = a.len + b.len;
    const buf = if (n <= small.len) small[0..n] else try ts.allocator().alloc(Arg, n);
    defer if (n > small.len) ts.allocator().free(buf);
    @memcpy(buf[0..a.len], a);
    @memcpy(buf[a.len..], b);
    return ts.list(buf);
}

pub fn instantiate(s: anytype, g: Term, rigid: bool) anyerror!Term {
    var k = s.ts.get(g);
    switch (k) {
        inline .is_trait, .is_projection, .outlives_region, .outlives_ty => |*p| {
            if (p.regions == 0) return g;
            var buf: [256]Arg = undefined;
            if (p.regions > buf.len) return error.BinderOverflow;
            const u = if (rigid) try s.table.enter() else 0;
            for (buf[0..p.regions], 0..) |*v, i| {
                v.* = .of(
                    .region,
                    if (rigid)
                        try s.ts.make(.{ .re_placeholder = .{ .universe = u, .index = @intCast(i) } })
                    else
                        try s.table.fresh(.region, .general),
                );
            }
            const list = try s.ts.list(buf[0..p.regions]);
            p.regions = 0;
            inline for (comptime std.meta.fieldNames(@TypeOf(p.*))) |name| {
                const field = &@field(p.*, name);
                if (@TypeOf(field.*) == Term) field.* = try fold.open(s.ts, field.*, list);
                if (@TypeOf(field.*) == Arg) field.* = .of(field.sort, try fold.open(s.ts, field.term(), list));
            }
            return s.ts.make(k);
        },
        else => return g,
    }
}

pub const Instance = struct { def: Def, args: Term };
const Attempt = struct { result: Result, args: Term = .no_args };
/// What a goal that needs itself through this one may conclude: a coinductive trait holds. A projection has no value
/// from itself, yet passes the question on, as in `struct S(AtomicPtr<S>)`: `S: Sized` needs `<*mut S as P>::Storage`,
/// whose impl needs `S: Sized`.
const Cycle = enum { fails, passes, holds };
const Frame = struct { key: Term, cycle: Cycle, above: ?*Frame, fields: bool = false };
/// A goal that holds if the goal at `low` of the stack does, which is not proved to the end yet.
const Rewriting = struct { alias: Term, depth: usize, up: ?*const Rewriting };
const Held = struct { origin: Ref, low: usize, regional: bool, reads: Set };
const Trial = struct { origin: Ref, value: Term, turns: u128, regional: bool };
/// A goal that had no answer while the goals at `turns` were open, for one version of the variables.
const Stuck = struct { origin: Ref, turns: u128, version: u64, reads: Set };
const settled = std.math.maxInt(usize);
const Canonical = struct {
    ts: ty.Types,
    ids: IdMap(Term, Term) = .empty,
    small: [8]struct { Term, Term } = undefined,
    used: usize = 0,
    count: u32 = 0,
    /// Variables below this keep their names, and the others are numbered from `first` on.
    base: u32 = 0,
    first: u32 = 0,

    pub inline fn skips(_: *const Canonical, t: Term) bool {
        return !t.isLocal();
    }

    pub fn visit(c: *Canonical, t: Term) anyerror!Term {
        if (!t.isLocal()) return t;
        for (c.small[0..c.used]) |pair| if (pair[0] == t) return pair[1];
        if (c.ids.get(t)) |v| return v;
        var k = c.ts.get(t);
        const value = switch (k) {
            inline .infer, .re_infer, .ct_infer => |*v| blk: {
                if (v.id < c.base) break :blk t;
                v.id = c.first + c.count;
                c.count += 1;
                break :blk try c.ts.make(k);
            },
            else => try fold.mapChildren(c.ts, t, c),
        };
        if (c.used < c.small.len) {
            c.small[c.used] = .{ t, value };
            c.used += 1;
        } else try c.ids.put(c.ts.allocator(), t, value);
        return value;
    }
};
/// New variables for the numbered ones.
const Opened = struct {
    /// Above every variable of a table, whose place the next search would give another meaning.
    const first = 1 << 31;
    table: *infer.Table,
    ids: IdMap(Term, Term) = .empty,

    pub inline fn skips(_: *const Opened, t: Term) bool {
        return !t.isLocal();
    }

    pub fn visit(o: *Opened, t: Term) anyerror!Term {
        const ts = o.table.ts;
        if (!t.isLocal()) return t;
        if (o.ids.get(t)) |v| return v;
        const value = switch (ts.get(t)) {
            .infer => |v| if (v.id < first) return t else try o.table.fresh(.ty, v.kind),
            .re_infer => |v| if (v.id < first) return t else try o.table.fresh(.region, .general),
            .ct_infer => |v| if (v.id < first) return t else try o.table.fresh(.const_, .general),
            else => try fold.mapChildren(ts, t, o),
        };
        try o.ids.put(ts.allocator(), t, value);
        return value;
    }
};
/// A type that the goal's answer fixes, and what it must equal.
pub const Expansion = struct { value: ?Term = null, expected: Term = .err };

/// What a goal takes of `remaining`. One such as `T: Send` takes 1: it does not branch, and its answer is kept.
const branching = 128;

pub fn Solver(comptime Q: type) type {
    return struct {
        const Self = @This();
        ts: ty.Types,
        q: Q,
        table: *infer.Table,
        cache: *Cache,
        env: Term,
        /// The innermost open goal.
        stack: ?*Frame = null,
        /// Open goals that count as one with the goal above them.
        rewritten: usize = 0,
        /// Whether a goal that is open is there only to be refuted.
        refuting: bool = false,
        /// How many goals may be open.
        limit: usize = recursion.goals(recursion.default),
        depth: usize = 0,
        /// The aliases that `normalize` is rewriting, each found alone in the value of the one before.
        rewriting: ?*const Rewriting = null,
        // Branching searches can exhaust work long before exhausting stack.
        goal_limit: usize = 8192,
        remaining: usize = 0,
        /// Whether a goal was given up at `limit` or `goal_limit`. Whoever lowers them reads and clears it.
        cut: bool = false,
        /// Goals that no kept answer of the search settled at once.
        cycles: usize = 0,
        /// The lowest goal of the stack that the proofs since the last goal began rest on.
        low: usize = settled,
        /// The goals of the stack that the cycles which proved nothing came back to, a bit for each.
        turns: u128 = 0,
        /// What an alias is while the goals at `turns` are open. Bounds on many aliases ask for each alias's value
        /// inside every other's, so without these the work is the number of orders to ask them in.
        trials: std.array_hash_map.Auto(Term, Trial) = .empty,
        /// Types that hold each other around an unknown one give no answer on any path between them. Without these,
        /// the work is the number of paths.
        stuck: std.array_hash_map.Auto(Term, Stuck) = .empty,
        /// Without these, types that hold each other are proved again on every path between them.
        held: std.array_hash_map.Auto(Term, Held) = .empty,
        closure_reads: usize = 0,
        /// The closures of this body that the goal which is proved now asked about.
        asked: Set = .none,
        /// Whether the goals proved so far compared types whose lifetimes this
        /// table does not know. Kept with each cached answer. The root goal
        /// then owes itself, so no caller can take the answer for a full proof.
        regional: bool = false,
        /// Set by `evaluate` as it returns: this goal's own step ignored no lifetime.
        uniform: bool = false,
        /// The two impls that this solver compares.
        ordering: ?*specialize.Pair = null,

        pub fn init(q: Q, table: *infer.Table, cache: *Cache, env: Term) Self {
            return .{
                .ts = table.ts,
                .q = q,
                .table = table,
                .cache = cache,
                .env = env,
                .limit = recursion.goals(recursion.of(q)),
            };
        }

        pub fn askedAbout(s: *Self, set: Set) !void {
            if (set == .none) return;
            s.closure_reads +%= 1;
            s.asked = try s.table.learned.join(s.table.a, s.asked, set);
        }

        pub fn closure(s: *Self, d: Def) !query.Callable {
            // The signature of a closure in the body that this table checks can still hold variables. Any
            // other closure's is final, and so is what depends on it.
            if (s.table.closures.get(d)) |own| {
                try s.askedAbout(try s.table.learned.only(s.table.a, d));
                return own;
            }
            return s.q.callable(d);
        }

        /// What it yields and returns. What it holds while suspended is `s.q.held`'s to say.
        pub fn coroutine(s: *Self, d: Def) !query.Coroutine {
            if (s.table.coroutines.get(d)) |own| {
                try s.askedAbout(try s.table.learned.only(s.table.a, d));
                return own;
            }
            return s.q.coroutine(d);
        }

        pub fn require(s: *Self, tr: Def, t: Term) anyerror!Result {
            return s.prove(try s.traitGoal(tr, try s.ts.list(&.{.of(.ty, t)})));
        }

        pub fn traitGoal(s: *Self, tr: Def, args: Term) !Term {
            return s.ts.traitGoal(tr, args);
        }

        pub fn object(s: *Self, t: Term, target: Term) anyerror!Result {
            return bounds.object(s, t, target);
        }

        /// The key of `g` in the tables that all searches share. Whether lifetimes count is part of the question: one
        /// that keeps them would otherwise read a value without any, or a proof that ignored some, and which came first
        /// decide.
        fn sharedKey(s: *const Self, kind: enum { answer, refused_below }, g: Term) u64 {
            const bits: u64 = switch (kind) {
                .answer => if (s.table.erased) 0b010 else 0b011,
                .refused_below => if (s.table.erased) 0b001 else 0b101,
            };
            return bits << 61 | @as(u64, @backingInt(s.env)) << 30 | @backingInt(g);
        }

        // Only for speculative selection. A hit cannot replay variable bindings.
        pub fn mayApply(s: *Self, input: Term, local: *IdMap(Term, bool)) anyerror!bool {
            const g = try s.table.resolve(input);
            const global = !g.isLocal() and !s.env.isLocal();
            const reusable = !global and !s.env.isLocal() and s.table.universe == 0;
            var canonical: Canonical = .{ .ts = s.ts };
            defer canonical.ids.deinit(s.ts.allocator());
            const key = if (reusable and g.isLocal()) try canonical.visit(g) else g;
            const negative = s.sharedKey(.refused_below, g);
            if (global and s.cache.slot(negative).load(.monotonic) == negative) {
                s.cache.met(s.q, .slots, s.cache.slotAt(negative));
                return false;
            }
            const making: Making = .start(s.q, s.cache);
            defer making.end();
            if (reusable) if (local.get(key)) |hit| return hit;
            const snap = s.table.snapshot();
            defer s.table.rollback(snap);
            const reads = s.closure_reads;
            const cycles = s.cycles;
            const result = try s.prove(g);
            const ok = switch (result.status) {
                .yes => true,
                .no => false,
                .ambiguous => true,
                .overflow => return error.MethodPredicateOverflow,
            };
            if (reads == s.closure_reads and cycles == s.cycles) {
                if (global) {
                    // prove already remembers direct rejections. A failed
                    // subgoal can only be reused here, without diagnostics.
                    if (!ok and result.failed != g) s.store(negative, negative);
                } else if (reusable) try local.put(s.table.a, key, ok);
            }
            return ok;
        }

        /// Proves the open goal in another form. The limit counts the two as one.
        fn rewrite(s: *Self, form: Term) anyerror!Result {
            s.rewritten += 1;
            defer s.rewritten -= 1;
            return s.prove(form);
        }

        /// Normalizes what the open goal names. rustc does it at the goal's own depth, and goes deeper only for
        /// an alias in the value that it finds.
        fn normalizeNamed(s: *Self, t: *Term) anyerror!Result {
            s.rewritten += 1;
            defer s.rewritten -= 1;
            return s.normalize(t);
        }

        pub fn prove(s: *Self, input: Term) anyerror!Result {
            const result = try s.search(input);
            if (s.depth != 0 or s.table.loops.items.items.len == 0) return result;
            return switch (result.status) {
                .yes, .overflow => result,
                .no, .ambiguous => {
                    const other = try @import("../members.zig").prove(s, input) orelse return result;
                    if (other.status == .yes and s.sensitive(input)) try s.oweGoal(try s.table.resolve(input), true);
                    return other;
                },
            };
        }

        fn search(self: *Self, input: Term) anyerror!Result {
            const resolved_goal = if (input.isLocal()) try self.table.resolve(input) else input;
            const global = !resolved_goal.isLocal() and !self.env.isLocal();
            const cache_key = self.sharedKey(.answer, resolved_goal);
            const rejected = cache_key | (1 << 63);
            if (global) {
                const hit = self.cache.slot(cache_key).load(.monotonic);
                if (hit == cache_key or hit == cache_key | regional_bit or hit == rejected) {
                    self.cache.met(self.q, .slots, self.cache.slotAt(cache_key));
                }
                if (hit == cache_key or hit == cache_key | regional_bit) {
                    if (hit != cache_key) try self.ignored(resolved_goal);
                    return yes;
                }
                if (hit == rejected) return no(resolved_goal);
            }
            if (self.depth == 0) {
                self.remaining = self.goal_limit * branching;
                try self.table.newSearch();
                self.low = settled;
                self.turns = 0;
            }
            // Each condition of an adapter asks for the inner iterator's item again: without this, the
            // work doubles or worse with every adapter.
            const again: ?Term = if (global) resolved_goal else try self.answerKey(resolved_goal);
            if (again) |table_key| {
                if (self.table.proof(table_key)) |found| {
                    if (try self.same(table_key, found.goal, resolved_goal)) {
                        recording.met(self.q, found.origin);
                        try self.table.oweAgain(found);
                        self.regional = self.regional or found.regional;
                        return yes;
                    }
                }
            }
            if (again) |table_key| {
                if (self.table.answer(table_key)) |found| {
                    if (found.status != .yes or try self.same(table_key, found.goal, resolved_goal)) {
                        recording.met(self.q, found.origin);
                        try self.askedAbout(found.reads);
                        self.regional = self.regional or found.regional;
                        return switch (found.status) {
                            .yes => yes,
                            .no => .{ .status = .no, .failed = found.failed },
                            .ambiguous => .{ .status = .ambiguous, .failed = found.failed },
                        };
                    }
                }
            }
            if (comptime @hasField(@TypeOf(self.q.*), "deepest")) {
                self.q.deepest = @max(self.q.deepest, self.depth - self.rewritten);
            }
            if (self.depth - self.rewritten >= self.limit or self.depth >= nesting.limit) {
                self.cut = true;
                return overflow(resolved_goal);
            }
            const key = if (resolved_goal.isLocal()) blk: {
                var c: Canonical = .{ .ts = self.ts };
                defer c.ids.deinit(self.ts.allocator());
                break :blk try c.visit(resolved_goal);
            } else resolved_goal;
            // A placeholder belongs to a binder that ends with the trial.
            const open = again != null and !self.ts.flags(resolved_goal).has_placeholder;
            const shared = open and !global;
            // An adapter with a closure asks for the parser inside it once per condition. A trial that is undone
            // forgets `answers`, and without these the work doubles with every adapter. One about a closure of this
            // body needs them even without a variable: no search after this one has its answer.
            const own = open and
                self.table.loops.items.items.len == 0 and
                (!global or self.table.closures.count() + self.table.coroutines.count() != 0);
            const view: infer.View = .{ .env = if (self.env.isLocal()) null else self.env, .cache = self.cache };
            const own_key = if (own) try self.ownForm(resolved_goal, resolved_goal) else resolved_goal;
            if (shared) {
                if (self.table.form(key, view)) |found| {
                    recording.met(self.q, found.origin);
                    return switch (found.status) {
                        .yes => yes,
                        .no => no(resolved_goal),
                        .ambiguous => ambiguous,
                    };
                }
            }
            if (own) {
                if (self.table.localForm(own_key, view)) |found| {
                    if (found.goal == own_key or try self.replay(resolved_goal, found.goal)) {
                        recording.met(self.q, found.origin);
                        try self.askedAbout(found.reads);
                        if (found.regional) {
                            self.regional = true;
                            if (self.depth == 0) try self.oweGoal(resolved_goal, !found.inner);
                        }
                        return switch (found.status) {
                            .yes => yes,
                            .no => no(resolved_goal),
                            .ambiguous => ambiguous,
                        };
                    }
                }
            }
            const version = self.table.version.id;
            if (own and self.stuck.count() != 0) {
                if (self.stuck.get(own_key)) |found| {
                    if (found.version == version and self.unknownAbove()) {
                        self.cycles +%= 1;
                        self.turns |= found.turns;
                        recording.met(self.q, found.origin);
                        try self.askedAbout(found.reads);
                        return ambiguous;
                    }
                }
            }
            // Of its own: the answer is kept for others, who read no more than it did.
            const making: Making = .start(self.q, self.cache);
            defer making.end();
            const cycle: Cycle = switch (self.ts.get(resolved_goal)) {
                .is_trait => |p| blk: {
                    const f = (try self.q.trait(p.trait)).flags;
                    break :blk if (p.polarity == .positive and (f.auto or f.coinductive)) .holds else .fails;
                },
                .is_projection => .passes,
                else => .fails,
            };
            var all = cycle == .holds;
            var guarded = false;
            // From here up, a cycle back to a goal proves it.
            var proves = self.depth;
            var i = self.depth;
            var next = self.stack;
            while (next) |above| : (next = above.above) {
                i -= 1;
                all = all and above.cycle != .fails;
                if (all) proves = i;
                if (above.key == key) {
                    // Going round again ends at the trait goal in between.
                    if (cycle == .passes and guarded) break;
                    self.cycles +%= 1;
                    // A repeated field goal can close through e.g. Box<T>. The
                    // written impl search must have finished before this edge.
                    if ((all or above.fields) and !resolved_goal.isLocal() and !self.env.isLocal()) {
                        self.low = @min(self.low, i);
                        return yes;
                    }
                    self.turns |= bit(i);
                    return ambiguous;
                }
                guarded = guarded or above.cycle == .holds;
            }
            if (global and cycle == .holds) {
                if (self.held.get(resolved_goal)) |known| {
                    if (known.low >= proves) {
                        self.cycles +%= 1;
                        self.low = @min(self.low, known.low);
                        recording.met(self.q, known.origin);
                        try self.askedAbout(known.reads);
                        self.regional = self.regional or known.regional;
                        return yes;
                    }
                }
            }
            // Only a goal that opens is work: an answer that is there costs nothing.
            const cost: usize = if (global and cycle == .holds) 1 else branching;
            if (self.remaining < cost) {
                self.cut = true;
                return overflow(resolved_goal);
            }
            self.remaining -= cost;
            const above_asked = self.asked;
            self.asked = .none;
            // Without room for the set it depends on more than one can say.
            defer self.asked = self.table.learned.join(self.table.a, self.asked, above_asked) catch .unknown;
            const before = self.cycles;
            const place = self.depth;
            const below = self.low;
            self.low = settled;
            defer self.low = @min(self.low, below);
            const others = self.turns;
            self.turns = 0;
            defer self.turns |= others;
            defer if (self.trials.count() != 0) self.finish(place);
            // What this goal waits for, once it is known to have no answer until then.
            var waits: ?u128 = null;
            defer if (self.stuck.count() != 0) self.unstick(place, version, waits);
            const inside = self.held.count();
            errdefer self.held.shrinkRetainingCapacity(inside);
            defer if (place == 0) self.held.clearAndFree(self.table.a);
            var frame: Frame = .{ .key = key, .cycle = cycle, .above = self.stack };
            self.stack = &frame;
            self.depth += 1;
            defer {
                self.stack = frame.above;
                self.depth -= 1;
            }
            const snap = self.table.snapshot();
            errdefer self.table.rollback(snap);
            if (comptime @import("builtin").is_test) {
                _ = self.cache.proofs.fetchAdd(1, .monotonic);
                if (self.depth == 1) _ = self.cache.evaluations.fetchAdd(1, .monotonic);
            }
            const outside = self.regional;
            self.regional = false;
            self.uniform = false;
            defer self.regional = self.regional or outside;
            const closed_goal = self.concrete(resolved_goal);
            const stated = closed_goal and try bounds.stated(self, resolved_goal);
            const last = closed_goal and !stated;
            const impls = if (last) self.table.snapshot() else undefined;
            var result = (if (stated)
                self.inScope(resolved_goal)
            else
                self.evaluate(resolved_goal, !last)) catch |err| switch (err) {
                error.InferenceOverflow, error.FoldOverflow, error.BinderOverflow => overflow(resolved_goal),
                else => {
                    if (last) self.table.rollback(impls);
                    return err;
                },
            };
            if (last) {
                if (result.status == .yes) self.table.commit(impls) else {
                    self.table.rollback(impls);
                    const found = bounds.search(
                        self,
                        resolved_goal,
                        self.table.shallow(try bounds.subject(self, resolved_goal)),
                    ) catch |err| switch (err) {
                        error.InferenceOverflow, error.FoldOverflow, error.BinderOverflow => overflow(resolved_goal),
                        else => return err,
                    };
                    if (found) |f| {
                        if (f.status == .yes or f.status == .overflow) {
                            self.uniform = false;
                            result = f;
                        }
                    }
                }
            }
            const inner = self.regional;
            const regional = result.status == .yes and (inner or (!self.uniform and self.sensitive(resolved_goal)));
            self.regional = regional;
            const independent = self.asked == .none;
            // The cache has no room for a debt, so a proof that owes one runs again.
            const indebted = self.table.owed.items.len != snap.owed;
            // An answer may be kept only if it needs no goal that is still open above this one. `low` and `turns` name
            // every goal that something below came back to: `low` where the cycle proved it, `turns` where it did not.
            // If none is above this goal, then neither a yes nor a no can change with who asks: asked alone, the same
            // cycles end at the same goals. What was asked on the way is not closed by this, and has its own test here.
            const own_bit = if (place <= shared_bit) bit(place) else 0;
            const closed = self.low >= place and self.turns & ~own_bit == 0;
            if (result.status != .yes) {
                self.held.shrinkRetainingCapacity(inside);
                // The next goal at this depth is another one.
                if (self.low >= place) self.low = settled;
            } else if (self.low >= place) {
                // Nothing below is open, so what rested on this goal holds too.
                for (self.held.keys()[inside..], self.held.values()[inside..]) |held, by| {
                    if (by.reads == .none and !indebted) {
                        const slot = self.sharedKey(.answer, held);
                        self.store(slot, if (by.regional or regional) slot | regional_bit else slot);
                    }
                }
                self.held.shrinkRetainingCapacity(inside);
                self.low = settled;
            } else {
                for (self.held.values()[inside..]) |*by| {
                    by.low = @min(by.low, self.low);
                    by.regional = by.regional or regional;
                }
                if (global and cycle == .holds and !indebted) {
                    // One that is there could not be used here, but still can where it was found.
                    const kept = try self.held.getOrPut(self.table.a, resolved_goal);
                    if (!kept.found_existing) {
                        kept.value_ptr.* = .{
                            .origin = recording.origin(self.q),
                            .low = self.low,
                            .regional = regional,
                            .reads = self.asked,
                        };
                    }
                }
            }
            self.turns &= ~own_bit;
            // Without a cycle the table keeps the answer, and what asked can be kept too.
            if (own and result.status == .ambiguous and self.low == settled and before != self.cycles) {
                waits = self.turns;
                try self.stuck.put(self.table.a, own_key, .{
                    .origin = recording.origin(self.q),
                    .turns = self.turns,
                    .version = version,
                    .reads = self.asked,
                });
            }
            // Without an answer nothing is kept: a coinductive goal above may still give one.
            if (closed) switch (result.status) {
                .yes, .no => self.cycles = before,
                .ambiguous, .overflow => {},
            };
            if (independent and !indebted and result.status == .yes) {
                // Only the fixed point at the root can publish provisional successes.
                if (global and (before == self.cycles or self.depth == 1)) {
                    self.store(cache_key, if (regional) cache_key | regional_bit else cache_key);
                }
            }
            if (global and
                independent and
                before == self.cycles and
                result.status == .no and
                result.failed == resolved_goal and
                result.field == null)
                self.store(cache_key, rejected);
            if ((global and independent) or result.status != .yes) {
                if (result.failed) |f| {
                    if (f.isLocal()) {
                        result.failed = resolved_goal;
                        result.field = null;
                    }
                }
                if (indebted and result.status == .yes) try self.keepOwed(snap) else self.table.rollback(snap);
            } else self.table.commit(snap);
            if (regional and self.depth == 1) try self.oweGoal(resolved_goal, !inner);
            // A cached rejection has no room for the offending field.
            if (result.field != null) return result;
            // What every search shares needs no copy here.
            if (global and
                independent and
                !indebted and
                before == self.cycles and
                (result.status == .yes or result.failed == resolved_goal))
            {
                return result;
            }
            if (again) |table_key| {
                if (before == self.cycles) {
                    const status: @FieldType(infer.Answer, "status") = switch (result.status) {
                        .yes => .yes,
                        .no => .no,
                        .ambiguous => .ambiguous,
                        .overflow => return result,
                    };
                    const goal = if (status == .yes) try self.table.resolve(resolved_goal) else resolved_goal;
                    if (shared and independent and !indebted and !regional and goal == resolved_goal) {
                        try self.table.rememberForm(key, status, view, recording.origin(self.q));
                    } else {
                        if (own and !indebted and version == self.table.version.id)
                            try self.table.rememberLocalForm(own_key, .{
                                .origin = recording.origin(self.q),
                                .goal = try self.ownForm(resolved_goal, goal),
                                .status = status,
                                .reads = self.asked,
                                .regional = regional,
                                .inner = inner,
                                .view = view,
                            });
                        if (!(indebted and
                            independent and
                            status == .yes and
                            !self.env.isLocal() and
                            try self.table.rememberProof(
                                table_key,
                                goal,
                                regional,
                                snap.owed,
                                recording.origin(self.q),
                            )))
                        {
                            try self.table.remember(.{
                                .origin = recording.origin(self.q),
                                .key = table_key,
                                .goal = goal,
                                .failed = result.failed,
                                .status = status,
                                .regional = regional,
                                .reads = self.asked,
                            });
                        }
                    }
                }
            }
            return result;
        }

        fn store(s: *Self, k: u64, answer: u64) void {
            s.cache.slot(k).store(answer, .monotonic);
            s.cache.made(s.q, .slots, s.cache.slotAt(k));
        }

        /// `value` with only this search's variables numbered, in the order of `g` and then its own: a closure's
        /// signature can name the others.
        fn ownForm(s: *Self, g: Term, value: Term) !Term {
            if (!g.isLocal()) return value;
            var c: Canonical = .{ .ts = s.ts, .base = s.table.base, .first = Opened.first };
            defer c.ids.deinit(s.ts.allocator());
            const key = try c.visit(g);
            return if (value == g) key else c.visit(value);
        }

        /// Gives the variables of `g` what an answer in `ownForm` bound them to.
        fn replay(s: *Self, g: Term, found: Term) !bool {
            var opened: Opened = .{ .table = s.table };
            defer opened.ids.deinit(s.ts.allocator());
            return eq(s.table, g, try opened.visit(found));
        }

        /// All goals from this place on share the last bit. While it is set, one of them counts as open until the
        /// goal at `shared_bit` ends, so an answer can be found again needlessly but is never kept wrongly.
        const shared_bit = @bitSizeOf(@FieldType(Self, "turns")) - 1;

        fn bit(place: usize) u128 {
            return @as(u128, 1) << @intCast(@min(place, shared_bit));
        }

        /// What was found while the goal at `place` was open says nothing after it.
        fn finish(s: *Self, place: usize) void {
            if (place == 0) return s.trials.clearAndFree(s.table.a);
            var i = s.trials.count();
            while (i > 0) {
                i -= 1;
                if (s.trials.values()[i].turns & bit(place) != 0) s.trials.swapRemoveAt(i);
            }
        }

        /// The goal at `place` ends. Where it has no answer itself, what waited for it waits for what it does.
        fn unstick(s: *Self, place: usize, version: u64, waits: ?u128) void {
            if (place == 0) return s.stuck.clearAndFree(s.table.a);
            var i = s.stuck.count();
            while (i > 0) {
                i -= 1;
                const found = &s.stuck.values()[i];
                if (found.turns & bit(place) == 0) continue;
                if (waits != null and found.version == version and place < shared_bit) {
                    found.turns = (found.turns & ~bit(place)) | waits.?;
                } else s.stuck.swapRemoveAt(i);
            }
        }

        /// Whether every open goal has a variable. A cycle back to one without any can prove it, and then a goal
        /// below it that had no answer elsewhere has one here.
        fn unknownAbove(s: *const Self) bool {
            var open = s.stack;
            while (open) |above| : (open = above.above) if (!s.ts.flags(above.key).has_infer) return false;
            return true;
        }

        /// Who asks for an associated type's value brings a new variable for it each time.
        fn answerKey(s: *Self, g: Term) !Term {
            var k = s.ts.get(g);
            if (k != .is_projection or k.is_projection.term.sort != .ty or k.is_projection.args.isLocal()) return g;
            const value = s.ts.get(k.is_projection.term.term());
            if (value != .infer or value.infer.kind != .general) return g;
            k.is_projection.term = .of(.ty, .err);
            return s.ts.make(k);
        }

        /// Gives `g`, whose answer has the key `k`, the value that `found` has.
        fn same(s: *Self, k: Term, found: Term, g: Term) !bool {
            return k == g or
                try eq(
                    s.table,
                    s.ts.field(found, .is_projection, .term).term(),
                    s.ts.field(g, .is_projection, .term).term(),
                );
        }

        pub fn ignored(s: *Self, g: Term) !void {
            s.regional = true;
            if (s.depth == 0) try s.oweGoal(g, false);
        }

        /// `goal` holds only if its lifetimes agree, which the table's owner has to show.
        /// `alone`: no other goal of its proof ignored one. A projection's term may only be an
        /// unbound variable here if the proof gave it its value.
        pub fn oweGoal(s: *Self, goal: Term, alone: bool) !void {
            if (s.table.erased) {
                try s.table.owed.append(s.table.a, .{
                    .open = alone and !outlives.mentions(s.ts, goal),
                    .def = .none,
                    .need = .{ .goal = goal },
                    .args = .no_args,
                });
            }
        }

        /// Whether the answer to `g` can depend on lifetimes.
        fn sensitive(s: *Self, g: Term) bool {
            const k = s.ts.get(g);
            // Learning a projection's value compares nothing with it.
            if (k == .is_projection and s.ts.tag(k.is_projection.term.term()) == .infer)
                return k.is_projection.args.isLocal() or outlives.mentions(s.ts, k.is_projection.args);
            // A variable can still become a type with lifetimes.
            if (!g.isLocal() and !outlives.mentions(s.ts, g)) return false;
            return switch (k) {
                inline .each_field, .is_trait => |p| !outlives.indifferent(s.q.langOf(p.trait)),
                .is_projection => true,
                else => false,
            };
        }

        /// Forget a finished proof's variables, but not what it owes.
        fn keepOwed(s: *Self, snap: infer.Snapshot) !void {
            const a = s.table.a;
            const kept = try a.dupe(outlives.Owed, s.table.owed.items[snap.owed..]);
            defer a.free(kept);
            // Only a region can stay open here. Two debts can name the same one, so where regions count it stays
            // one variable, a new one, as the search's own end with it.
            var numbered: Canonical = .{ .ts = s.ts, .base = @intCast(snap.vars), .first = Opened.first };
            defer numbered.ids.deinit(s.ts.allocator());
            for (kept) |*o| {
                inline for (.{ "args", "subject" }) |name| {
                    const v = &@field(o, name);
                    v.* = try s.table.resolve(v.*);
                    const erased = try fold.erase(s.ts, v.*);
                    if (erased.isLocal()) return error.OutlivesUndecided;
                    v.* = if (s.table.erased) erased else try numbered.visit(v.*);
                }
            }
            s.table.rollback(snap);
            var opened: Opened = .{ .table = s.table };
            defer opened.ids.deinit(s.ts.allocator());
            for (kept) |*o| {
                inline for (.{ "args", "subject" }) |name| {
                    @field(o, name) = try opened.visit(@field(o, name));
                }
            }
            try s.table.owed.appendSlice(a, kept);
        }

        /// A declared term as this table compares it. The types of an instance keep no lifetime, not even
        /// a binder's own: `for<'a> fn(&'a u8)`.
        pub fn asCompared(s: *Self, t: Term) !Term {
            if (s.cache.reveal != null) return fold.forCode(s.ts, t);
            return if (s.table.erased) fold.eraseKnown(s.ts, t) else t;
        }

        /// Matching ignored each `'static` in the header.
        pub fn oweHeader(s: *Self, id: Def, header: Term, args: Term) !void {
            if (!s.table.erased or !s.ts.flags(header).has_region) return;
            var walk: outlives.Permanent = .{ .ts = s.ts };
            defer walk.found.deinit(s.ts.allocator());
            _ = try walk.visit(header);
            // `impl P<'static> for U`: no type encloses this region, so it is owed itself.
            if (walk.here) try walk.found.append(s.ts.allocator(), .re_static);
            for (walk.found.items) |t| {
                const subject = try s.table.resolve(try s.asCompared(try fold.subst(s.ts, t, args)));
                try s.table.owed.append(s.table.a, .{ .def = id, .need = .header, .args = args, .subject = subject });
            }
        }

        /// `type I<'a> = () where Self: 'a`: the value does not show what the item asks of its own arguments.
        fn oweItem(s: *Self, item: Def, args: Term) !void {
            for (try s.q.predicates(item), 0..) |pred, i| if (outlives.is(s.ts, pred)) try s.owe(item, i, pred, args);
        }

        fn owe(s: *Self, def: Def, predicate: usize, pred: Term, args: Term) !void {
            const x = try outlives.instance(s.ts, pred, args);
            if (!x.binder) {
                if (try outlives.judge(s.ts, s.q, s.env, {}, x.subject, x.bound) == .proved) return;
                if (try outlives.implied(s.ts, s.q, def, pred, false)) return;
            }
            try s.table.owed.append(s.table.a, .{
                .def = def,
                .need = .{ .predicate = @intCast(predicate) },
                .args = args,
            });
        }

        /// Whether the bounds in scope are asked after the impls: `u8: Tr` and `<u8 as Tr>::X` name nothing
        /// that they are about. To compare them with `<T as X>::Y: Tr` takes the value of `T::Y`, whose proof
        /// can need the same of the next such type. Those that are open already leave the answer provisional,
        /// so it is found again each time.
        fn concrete(s: *Self, g: Term) bool {
            if (s.env == Term.no_args) return false;
            const args = switch (s.ts.get(g)) {
                .is_trait => |p| if (p.polarity == .positive and p.regions == 0) p.args else return false,
                .is_projection => |p| if (p.regions == 0) p.args else return false,
                else => return false,
            };
            const flags = s.ts.flags(args);
            if (flags.has_param or flags.has_infer or flags.has_placeholder or flags.has_err) return false;
            // These have bounds of their own, which come first.
            // `<<impl E as E>::J as I>::X` has what `impl E` declares of its J.
            var of = s.ts.items(args)[0].term();
            while (true) switch (s.ts.get(of)) {
                .dynamic => return false,
                .alias => |a| {
                    if (a.kind != .projection) return false;
                    of = s.ts.items(a.args)[0].term();
                },
                else => return true,
            };
        }

        /// Only the bounds in scope answer.
        fn inScope(s: *Self, g: Term) anyerror!Result {
            return try bounds.search(s, g, s.table.shallow(try bounds.subject(s, g))) orelse no(g);
        }

        /// `in_scope`: ask the bounds in scope too.
        fn evaluate(solver: *Self, input: Term, in_scope: bool) anyerror!Result {
            const terms = solver.ts;
            const goal = try instantiate(solver, input, true);
            if (terms.flags(goal).has_err) return yes;
            var kind = terms.get(goal);
            const args = switch (kind) {
                inline .is_trait, .is_projection => |predicate| predicate.args,
                inline .outlives_region, .outlives_ty => |predicate, tag| {
                    // Nobody would learn of this debt: callers record it with its declaration.
                    const subject = if (tag == .outlives_ty) predicate.ty else predicate.a;
                    const bound = if (tag == .outlives_ty) predicate.region else predicate.b;
                    return switch (try outlives.judge(terms, solver.q, solver.env, {}, subject, bound)) {
                        .proved => yes,
                        .open => if (terms.tag(bound) == .re_infer or terms.tag(subject) == .re_infer)
                            yes
                        else
                            ambiguous,
                        .owed => error.RegionObligation,
                    };
                },
                .each_field => return @import("../members.zig").checkFields(solver, goal, null),
                .const_holds => |predicate| {
                    // Inside the declaring item the condition is a premise.
                    for (terms.items(solver.env)) |entry| if (entry.term() == goal) return yes;
                    const flags = terms.flags(predicate.value);
                    if (flags.has_infer or flags.has_param or flags.has_placeholder) return ambiguous;
                    const value = try @import("constant.zig").value(solver.q, predicate.value, terms) orelse
                        return ambiguous;
                    const k = terms.get(value);
                    if (k != .ct_int or k.ct_int.ty != ty.Term.bool) return error.InvalidConstCondition;
                    const x = k.ct_int;
                    return if (x.w0 == 1 and x.w1 | x.w2 | x.w3 == 0) yes else no(goal);
                },
                .const_has_type => |predicate| return switch (terms.get(predicate.value)) {
                    inline .ct_int, .ct_tree => |v| if (try eq(solver.table, v.ty, predicate.ty)) yes else no(goal),
                    .ct_infer => ambiguous,
                    .ct_param => blk: {
                        for (terms.items(solver.env)) |entry| {
                            const fact = terms.get(entry.term());
                            if (fact == .const_has_type and fact.const_has_type.value == predicate.value)
                                break :blk if (try eq(solver.table, fact.const_has_type.ty, predicate.ty))
                                    yes
                                else
                                    no(goal);
                        }
                        return error.ConstTypeUnavailable;
                    },
                    .ct_unevaluated => |v| blk: {
                        const declared = try solver.asCompared(try fold.subst(
                            terms,
                            try solver.q.typeOf(v.def),
                            v.args,
                        ));
                        break :blk if (try eq(solver.table, declared, predicate.ty)) yes else no(goal);
                    },
                    else => error.ConstTypeUnavailable,
                },
                else => return error.UnsupportedPredicate,
            };
            const items = terms.items(args);
            if (items.len == 0) return error.MissingSelf;
            const self_type = items[0].term();
            if (terms.tag(self_type) == .infer) {
                if (kind == .is_trait and
                    (terms.field(self_type, .infer, .kind) == .general and
                        solver.q.langOf(kind.is_trait.trait) != null or
                        supplies(solver.q.langOf(kind.is_trait.trait))))
                {
                    if (!terms.flags(args).has_alias) {
                        if (try solver.integers(kind.is_trait, items, goal)) |outcome| return outcome;
                    }
                    return (try builtin.evaluate(solver, goal)) orelse ambiguous;
                }
                // A bound such as `T: Sized` must not choose T for the variable.
                if (terms.field(self_type, .infer, .kind) == .general) return ambiguous;
            }
            // `<?S as Tr>::X: Sn` waits for S, which a bound on `<T as Tr>::X` must not choose either.
            var of = self_type;
            while (terms.tag(of) == .alias) {
                const alias = terms.get(of).alias;
                if (alias.kind != .projection) break;
                of = solver.table.shallow(terms.items(alias.args)[0].term());
                if (terms.tag(of) == .infer and terms.field(of, .infer, .kind) == .general) return ambiguous;
            }
            // An alias answers with the bounds that it declares only where it has no value: in
            // `type C: Add<Output = Self::U>; type U = <Self::C as Add>::Output` they lead back to U.
            if (kind == .is_projection and terms.tag(self_type) == .alias and !self_type.isLocal()) {
                var value = self_type;
                if ((try solver.normalizeNamed(&value)).status == .yes and value != self_type) {
                    kind.is_projection.args = try replaceType(terms, args, self_type, value);
                    return solver.rewrite(try terms.make(kind));
                }
            }
            if (in_scope) if (try bounds.search(solver, goal, self_type)) |outcome| return outcome;
            if (kind == .is_projection and query.describes(solver.q, kind.is_projection.def))
                return (try builtin.evaluate(solver, goal)) orelse ambiguous;
            // Only the last field decides a size. The arguments' own values may need it:
            // `struct S(Cell<<*mut S as P>::X>)`, where `impl<T: Sized> P for *mut T`.
            if (kind == .is_trait and terms.flags(args).has_alias) {
                if (solver.q.langOf(kind.is_trait.trait)) |lang_item| {
                    if (lang_item == .sized or lang_item == .meta_sized) switch (terms.tag(self_type)) {
                        .adt, .tuple => if (try builtin.evaluate(solver, goal)) |answer| return answer,
                        else => {},
                    };
                }
            }
            if (terms.flags(args).has_alias) {
                var normalized = args;
                const answer = try solver.normalizeNamed(&normalized);
                // For ordinary traits, refutes re-enters this solver with fresh variables for projections.
                // The orphan check below still applies to the generalized goal and every nested obligation.
                if (answer.status == .ambiguous and kind == .is_trait and kind.is_trait.polarity == .positive and
                    (!solver.table.intercrate or
                        (solver.q.kind(kind.is_trait.trait) == .trait and
                            solver.q.langOf(kind.is_trait.trait) == null)))
                {
                    const refuted = try solver.refutes(kind.is_trait);
                    if (refuted.status == .no) return no(goal);
                    // One that ran out says nothing. Were it ambiguous to the refutation that asks, that would try
                    // its next impl, again down to the limit, and so would every one above it.
                    if (refuted.status == .overflow and solver.refuting) return refuted;
                }
                if (answer.status != .yes) return answer;
                // What is left unchanged are aliases that nothing here defines.
                if (normalized != try solver.table.resolve(args)) {
                    switch (kind) {
                        inline .is_trait, .is_projection => |*predicate| predicate.args = normalized,
                        else => unreachable,
                    }
                    const answer2 = try solver.rewrite(try terms.make(kind));
                    solver.uniform = true;
                    return answer2;
                }
            }
            if (kind == .is_trait) if (try solver.integers(kind.is_trait, items, goal)) |outcome| return outcome;
            const goal_trait = switch (kind) {
                .is_trait => |predicate| predicate.trait,
                .is_projection => |predicate| solver.q.parent(predicate.def) orelse
                    return error.MissingProjectionParent,
                else => unreachable,
            };
            const trait_args = if (kind == .is_projection) try query.front(solver.q, terms, goal_trait, args) else args;
            if (kind == .is_projection) if (try solver.rigid(goal, goal_trait, trait_args)) |answer| return answer;
            const neg = kind == .is_trait and kind.is_trait.polarity == .negative;
            const constness = if (kind == .is_trait) kind.is_trait.constness else .not;
            if (solver.q.langOf(goal_trait) == .error_union_from) {
                if (items.len != 2 or items[1].sort != .ty) return error.InvalidUnionFrom;
                const flags = terms.flags(args);
                if (flags.has_infer or flags.has_param or flags.has_placeholder) return ambiguous;
                const def = solver.q.lang(.error_union) orelse return error.MissingErrorUnion;
                const path = try @import("../unions.zig").injection(terms, def, self_type, items[1].term());
                if (kind == .is_trait) return if ((path != null) != neg) yes else no(goal);
                return if (try eq(solver.table, kind.is_projection.term.term(), path orelse return no(goal)))
                    yes
                else
                    no(goal);
            }
            if (solver.q.kind(goal_trait) == .trait_alias) {
                if (neg or kind != .is_trait or constness != .not) return error.UnsupportedTraitAliasGoal;
                const answer = (try solver.conditions(goal_trait, trait_args, constness, &.{})).result;
                solver.uniform = true;
                return answer;
            }
            // Two impls are compared for every crate: what another one may implement is open, at every depth, even
            // where an impl is there by now.
            if (solver.table.intercrate and
                !try orphan.knowable(
                    solver.q,
                    solver.ts,
                    solver.table.home orelse return error.NoHomeCrate,
                    goal_trait,
                    trait_args,
                ))
            {
                return ambiguous;
            }
            var chosen: ?Instance = null;
            var refused: ?Result = null;
            const reads = solver.closure_reads;
            var sole: ?Def = null;
            const outcome = try solver.choose(goal_trait, trait_args, neg, constness, &chosen, &refused, &sole);
            if (chosen) |inst| {
                const uniform = !solver.sensitive(goal) or (try solver.q.impl(inst.def)).trait.?.any_lifetimes;
                if (kind == .is_trait) {
                    solver.uniform = uniform;
                    return yes;
                }
                const predicate = kind.is_projection;
                const from = solver.given(goal_trait, trait_args, inst, predicate.def, args) catch |err|
                    return if (err == error.AmbiguousImpl) ambiguous else err;
                const subst = if (from) |i|
                    try concat(terms, terms.items(i.args), items[terms.items(trait_args).len..])
                else
                    args;
                if (items.len > terms.items(trait_args).len) if (from) |i| try solver.oweItem(i.def, subst);
                const value = try solver.asCompared(try fold.subst(
                    terms,
                    try solver.q.typeOf(if (from) |i| i.def else predicate.def),
                    subst,
                ));
                // An impl's region that nothing fixes matters only where the value names it.
                // A closure's signature brings variables of its own.
                if (value.isLocal() and !args.isLocal() and reads == solver.closure_reads) return ambiguous;
                const expected = predicate.term.term();
                // Learning the value compares nothing.
                const learns = uniform and terms.tag(solver.table.shallow(expected)) == .infer;
                if (value == expected) return yes;
                const answer = try solver.says(goal, value, expected);
                if (answer.status == .yes) solver.uniform = learns;
                return answer;
            }
            if (sole) |id| {
                if (kind == .is_projection and try solver.contradicts(id, goal_trait, trait_args, kind.is_projection)) {
                    return no(goal);
                }
            }
            if (outcome) |answer| return answer;
            if (neg) return refused orelse no(goal);
            if (comptime @hasDecl(@TypeOf(solver.q.*), "recipe")) {
                if (kind == .is_trait and constness == .not and terms.tag(self_type) == .adt) {
                    const a = terms.get(self_type).adt;
                    if (solver.q.recipe(goal_trait, a.def)) |op| {
                        return @import("given.zig").prove(solver, goal, goal_trait, trait_args, a, op);
                    }
                }
            }
            // An impl that names a type turns off an auto trait's structural
            // rule. Elsewhere a blanket impl's condition says nothing about
            // the types that the language covers itself.
            if (refused) |answer| if ((try solver.q.trait(goal_trait)).flags.auto) return answer;
            if (try builtin.evaluate(solver, goal)) |answer| {
                // These go part by part, and each part is a goal.
                solver.uniform = kind == .is_trait and
                    ((try solver.q.trait(goal_trait)).flags.auto or
                        if (solver.q.langOf(goal_trait)) |lang_item|
                            lang_item == .copy or lang_item == .clone
                        else
                            false);
                return answer;
            }
            // Every impl and builtin rule refused the goal as it stands. What inference
            // still learns only narrows it, unless the self type itself is open.
            if (openSelf(terms, self_type, solver.q.langOf(goal_trait))) return ambiguous;
            return refused orelse no(goal);
        }

        /// Whether the only impl that can still apply gives another value whatever the variables are:
        /// `<G<?T> as Tr>::X` is an `A<_>`, not a `B`, before anything says that `?T: Tr`.
        fn contradicts(
            s: *Self,
            id: Def,
            tr: Def,
            trait_args: Term,
            p: @FieldType(ty.Kind, "is_projection"),
        ) anyerror!bool {
            if (p.term.sort != .ty or s.ts.tag(s.table.shallow(p.term.term())) == .infer) return false;
            const imp = try s.q.impl(id);
            if (!imp.settles(s.q, id, imp.provides(s.q, p.def))) return false;
            const snap = s.table.snapshot();
            defer s.table.rollback(snap);
            const regional = s.regional;
            defer s.regional = regional;
            var goals: ArrayList(Term) = .empty;
            defer goals.deinit(s.table.a);
            const head = try s.instance(id, trait_args, &goals);
            if (head.result.status != .yes) return false;
            const from = s.given(tr, trait_args, .{ .def = id, .args = head.args }, p.def, p.args) catch |err|
                return if (err == error.AmbiguousImpl) false else err;
            const inst = from orelse return false;
            const own = s.ts.items(p.args)[s.ts.items(trait_args).len..];
            const value = try s.asCompared(try fold.subst(
                s.ts,
                try s.q.typeOf(inst.def),
                try concat(s.ts, s.ts.items(inst.args), own),
            ));
            const aliases = &s.table.obligations;
            const mark = aliases.items.len;
            defer aliases.shrinkRetainingCapacity(mark);
            const both = relate.generalizeValues(
                s.table,
                try s.ts.list(&.{ .of(.ty, value), p.term }),
                aliases,
                .refuse,
            ) catch |err| return if (err == error.EscapingAliasBinder) false else err;
            const sides = s.ts.items(both);
            return !try eq(s.table, sides[0].term(), sides[1].term());
        }

        /// `T: Tr` alone says nothing about `T::X`, which then equals only itself.
        /// The bound also hides every impl that could define `T::X`.
        fn rigid(s: *Self, g: Term, tr: Def, trait_args: Term) anyerror!?Result {
            const ts = s.ts;
            const p = ts.get(g).is_projection;
            const flags = ts.flags(trait_args);
            // A variable takes the bound's argument, as in a goal of the trait: over `A: Alloc<D>`, `<A as
            // Alloc<?N>>::Buf`.
            if (p.term.sort != .ty or
                !(flags.has_param or flags.has_alias or flags.has_placeholder or flags.has_infer))
            {
                return null;
            }
            const bound = try bounds.search(s, try s.traitGoal(tr, trait_args), ts.items(trait_args)[0].term()) orelse
                return null;
            if (bound.status != .yes) return bound;
            return try s.itself(g);
        }

        /// Proves a projection whose value is only its own alias.
        pub fn itself(s: *Self, g: Term) anyerror!Result {
            const ts = s.ts;
            const p = ts.get(g).is_projection;
            const alias = try s.table.resolve(try ts.make(.{ .alias = .{
                .kind = .projection,
                .def = p.def,
                .args = p.args,
            } }));
            var expected = p.term.term();
            const answer = try s.normalize(&expected);
            if (answer.status != .yes) return answer;
            return if (try eq(s.table, alias, expected)) yes else no(g);
        }

        /// Rewrites every alias that something here defines. An alias that is
        /// left equals only itself; its own arguments are rewritten.
        /// A term that comes out as it went in was equal whatever its lifetimes are, so the
        /// goal that asked ignores none. Whoever wrote the term owes that it is well formed.
        pub fn normalize(s: *Self, t: *Term) anyerror!Result {
            // Only a direct call goes on with the chain: a goal in between ends cycles by itself.
            const above = s.rewriting;
            s.rewriting = null;
            // A variable can be bound to an alias, which only the resolved term shows.
            if (t.isLocal() and (try s.table.holds(t.*)).has_alias) t.* = try s.table.resolve(t.*);
            const flags = s.ts.flags(t.*);
            if (!flags.has_alias) return yes;
            const shared = !s.env.isLocal();
            const closed = shared and !flags.has_infer;
            const k = s.sharedKey(.answer, t.*);
            const slot = s.cache.form(k);
            if (closed) {
                if (slot.get(k)) |hit| {
                    if (!hit.regional or s.depth != 0 or !s.table.erased) {
                        s.cache.met(s.q, .forms, s.cache.formAt(k));
                        s.regional = s.regional or (hit.regional and hit.value != t.*);
                        t.* = hit.value;
                        return yes;
                    }
                }
            }
            const original = t.*;
            if (closed) {
                if (s.trials.get(original)) |known| {
                    s.cycles +%= 1;
                    s.turns |= known.turns;
                    recording.met(s.q, known.origin);
                    s.regional = s.regional or (known.regional and known.value != original);
                    t.* = known.value;
                    return yes;
                }
            }
            const making: Making = .start(s.q, s.cache);
            defer making.end();
            const outside = s.regional;
            s.regional = false;
            defer s.regional = s.regional or outside;
            const below = s.low;
            s.low = settled;
            defer s.low = @min(s.low, below);
            const others = s.turns;
            s.turns = 0;
            defer s.turns |= others;
            const reads = s.closure_reads;
            const cycles = s.cycles;
            if (@import("builtin").is_test) _ = s.cache.normalizations.fetchAdd(1, .monotonic);
            const snap = s.table.snapshot();
            var retain_bindings = false;
            defer if (retain_bindings) s.table.commit(snap) else s.table.rollback(snap);
            const obligations = &s.table.obligations;
            const mark = obligations.items.len;
            defer obligations.shrinkRetainingCapacity(mark);
            var held: fold.Held = .{};
            defer held.levels.deinit(s.ts.allocator());
            var value = t.*;
            for (0..96) |_| {
                obligations.shrinkRetainingCapacity(mark);
                value = try relate.generalize(s.table, value, obligations, .{ .hold = &held });
                var rewritten = false;
                // Recursive projections can relocate the shared buffer.
                for (mark..obligations.items.len) |i| {
                    const o = obligations.items[i];
                    if (s.ts.tag(o.alias) == .ct_unevaluated) {
                        const literal = try @import("constant.zig").value(s.q, o.alias, s.ts) orelse
                            return if (o.alias.isLocal()) ambiguous else error.UnevaluatedConstant;
                        try s.table.bind(o.target, literal);
                        rewritten = true;
                        continue;
                    }
                    const a = s.ts.get(o.alias).alias;
                    switch (a.kind) {
                        .free => try s.table.bind(
                            o.target,
                            try s.asCompared(try fold.subst(s.ts, try s.q.typeOf(a.def), a.args)),
                        ),
                        .projection => {
                            // Alone, it has one answer for all that name it: a goal which found it must not see it open
                            // again.
                            if (shared and o.alias != original and !o.alias.isLocal()) {
                                var alone = o.alias;
                                // `T: A<X = <T as B>::Y> + B<Y = <T as A>::X>`: neither has a value.
                                var up = above;
                                while (up) |one| : (up = one.up) if (one.alias == alone) return overflow(t.*);
                                // `T: for<'a> P<'a, X = for<'b> fn(<T as P<'b>>::X)>`: each value names another one.
                                const chain: Rewriting = .{
                                    .alias = original,
                                    .depth = if (above) |one| one.depth + 1 else 1,
                                    .up = above,
                                };
                                if (chain.depth > s.limit) return overflow(t.*);
                                s.rewriting = &chain;
                                const r = try s.normalize(&alone);
                                if (r.status != .yes) return r;
                                try s.table.bind(o.target, alone);
                                if (alone != o.alias) rewritten = true;
                                continue;
                            }
                            const r = try s.prove(try s.ts.make(.{ .is_projection = .{
                                .regions = 0,
                                .def = a.def,
                                .args = a.args,
                                .term = .of(.ty, o.target),
                            } }));
                            // The rollback below ends this goal's variables; a caller may not see them.
                            if (r.status != .yes) {
                                return .{
                                    .status = r.status,
                                    .failed = if (r.failed) |f|
                                        (if (f.isLocal()) t.* else try held.release(s.ts, f))
                                    else
                                        null,
                                };
                            }
                        },
                        .opaque_ => {
                            var inner = a;
                            const r = try s.normalize(&inner.args);
                            if (r.status != .yes) return r;
                            const written = try s.ts.make(.{ .alias = inner });
                            const open = s.ts.flags(written);
                            const seen = if (open.has_infer or open.has_param or open.has_placeholder)
                                null
                            else
                                s.cache.reveal;
                            try s.table.bind(o.target, if (seen) |r2| try r2.run(r2.context, written) else written);
                        },
                        .inherent => return error.InherentProjection,
                    }
                    if (try s.table.resolve(o.target) != try s.table.resolve(o.alias)) rewritten = true;
                }
                value = try s.table.resolve(value);
                if (!rewritten or !s.ts.flags(value).has_alias) {
                    value = try held.release(s.ts, value);
                    const independent = closed and
                        !value.isLocal() and
                        reads == s.closure_reads and
                        s.table.owed.items.len == snap.owed;
                    retain_bindings = !independent;
                    if (independent) {
                        if (cycles == s.cycles) {
                            slot.put(if (s.regional) k | regional_bit else k, value);
                            s.cache.made(s.q, .forms, s.cache.formAt(k));
                        } else if (s.turns != 0 and s.low == settled) {
                            try s.trials.put(s.table.a, original, .{
                                .origin = recording.origin(s.q),
                                .value = value,
                                .turns = s.turns,
                                .regional = s.regional,
                            });
                        }
                    }
                    if (value == t.*) s.regional = false;
                    t.* = value;
                    return yes;
                }
            }
            return overflow(t.*);
        }

        // The orphan rules close a missing impl only if an upstream
        // crate cannot add it and no downstream crate can own an input.
        // `sole` is the impl that alone keeps the answer open.
        pub fn disjoint(s: *Self, input: Term, owner: Def) anyerror!bool {
            const goal = s.ts.get(try s.table.resolve(input));
            if (goal != .is_trait or goal.is_trait.polarity != .positive) return false;
            const tr = goal.is_trait.trait;
            if (s.q.kind(tr) != .trait) return false;
            const flags = (try s.q.trait(tr)).flags;
            if (flags.auto) return false;
            const args = s.ts.items(goal.is_trait.args);
            if (args.len == 0 or args[0].sort != .ty) return error.MissingSelf;
            if (s.q.langOf(tr)) |lang| switch (lang) {
                // The language makes functions, their pointers and closures callable. Any other type needs an impl.
                .@"fn", .fn_mut, .fn_once => if (s.ts.tag(args[0].term()) != .adt) return false,
                else => return false,
            };
            var local = tr.crate == owner.crate or flags.fundamental;
            for (args) |arg| {
                if (arg.sort != .ty) continue;
                switch (s.ts.get(arg.term())) {
                    .adt => |a| {
                        if ((try s.q.adt(a.def)).flags.fundamental) return false;
                        local = local or a.def.crate == owner.crate;
                    },
                    .prim, .arbitrary_int, .tuple, .array, .slice, .ptr, .fn_ptr => {},
                    else => return false,
                }
            }
            if (!local or s.q.db.index.unplaced.items.len != 0) return false;
            var it = s.q.implsOf(s.table.home, tr, query.SelfKey.of(s.ts, args[0].term()));
            while (it.next()) |id| {
                if (((try s.q.impl(id)).trait orelse return error.InherentInTraitIndex).polarity == .positive) {
                    return false;
                }
            }
            return true;
        }

        /// What the chosen impl has for the item `d` of `tr`. Null means the trait's default.
        fn given(s: *Self, tr: Def, trait_args: Term, inst: Instance, d: Def, args: Term) anyerror!?Instance {
            const imp = try s.q.impl(inst.def);
            const from: ?Instance = if (imp.provides(s.q, d)) |own|
                .{ .def = own, .args = inst.args }
            else
                try s.inherited(tr, trait_args, inst.def, d);
            // A more special impl may still apply, but not replace an item that is given for good.
            if (s.ts.flags(args).has_param and imp.has_defaults) {
                const giver = if (from) |i| s.q.parent(i.def) orelse return error.MissingImplParent else inst.def;
                if (!(try s.q.impl(giver)).settles(s.q, giver, if (from) |i| i.def else null)) {
                    return error.AmbiguousImpl;
                }
            }
            return from;
        }

        /// The body that a trait's method has for `args`, which can be open: an impl's or the trait's own.
        /// Null where a bound, an object or the language implements the trait.
        pub fn provider(s: *Self, method: Def, args: Term) anyerror!?Instance {
            const ts = s.ts;
            const tr = s.q.parent(method) orelse return error.NotTraitMethod;
            const trait_args = try query.front(s.q, ts, tr, args);
            if (try s.bounded(tr, trait_args)) return null;
            const inst = try s.selectImpl(tr, trait_args) orelse return null;
            const from = try s.given(tr, trait_args, inst, method, args) orelse return .{ .def = method, .args = args };
            return .{
                .def = from.def,
                .args = try concat(ts, ts.items(from.args), ts.items(args)[ts.items(trait_args).len..]),
            };
        }

        /// Every body that an impl gives `method` for open `args`, where a more special impl may still apply. One that
        /// fits only certain types has those in its arguments. Null where not all have a name, else whether the trait's
        /// own body is one too.
        pub fn providers(s: *Self, method: Def, args: Term, out: *ArrayList(Instance)) anyerror!?bool {
            const ts = s.ts;
            const tr = s.q.parent(method) orelse return error.NotTraitMethod;
            const trait_args = try query.front(s.q, ts, tr, args);
            const self = ts.items(trait_args)[0].term();
            if (ts.tag(self) == .alias) return null;
            var by_trait = false;
            var it = s.q.implsOf(s.table.home, tr, query.SelfKey.of(ts, self));
            while (it.next()) |id| {
                const header = (try s.q.impl(id)).trait orelse return error.InherentInTraitIndex;
                if (header.def != tr) continue;
                const before = s.table.snapshot();
                defer s.table.rollback(before);
                var open: ArrayList(Term) = .empty;
                defer open.deinit(s.table.a);
                var picked: Picked = .{ .table = s.table };
                defer picked.vars.deinit(s.table.a);
                var head = try s.instance(id, trait_args, &open);
                if (head.result.status == .no) {
                    open.clearRetainingCapacity();
                    head = try s.instance(id, try picked.visit(trait_args), &open);
                    if (head.result.status == .no) continue;
                }
                const status = (try s.conditions(id, head.args, .not, open.items)).result.status;
                const own = try picked.back(try s.table.resolve(head.args));
                if (status == .overflow or header.polarity != .positive or own.isLocal()) return null;
                const imp = try s.q.impl(id);
                const from: Instance = if (imp.provides(s.q, method)) |item|
                    .{ .def = item, .args = own }
                else
                    try s.inherited(tr, trait_args, id, method) orelse {
                        by_trait = true;
                        continue;
                    };
                try out.append(s.table.a, .{
                    .def = from.def,
                    .args = try concat(ts, ts.items(from.args), ts.items(args)[ts.items(trait_args).len..]),
                });
            }
            return if (by_trait or out.items.len != 0) by_trait else null;
        }

        /// Type parameters as types that a caller has yet to pick.
        const Picked = struct {
            table: *infer.Table,
            vars: std.AutoArrayHashMapUnmanaged(Term, Term) = .empty,
            closing: bool = false,

            /// `t` with the parameters that nothing picked in their places again.
            fn back(p: *Picked, t: Term) anyerror!Term {
                p.closing = true;
                return p.visit(t);
            }

            pub fn visit(p: *Picked, t: Term) anyerror!Term {
                const ts = p.table.ts;
                const k = ts.tag(t);
                if (!p.closing and (k == .param or k == .ct_param)) {
                    const slot = try p.vars.getOrPut(p.table.a, t);
                    if (!slot.found_existing) {
                        slot.value_ptr.* = try p.table.fresh(if (k == .param) .ty else .const_, .general);
                    }
                    return slot.value_ptr.*;
                }
                if (p.closing and (k == .infer or k == .ct_infer)) {
                    for (p.vars.keys(), p.vars.values()) |param, v| {
                        if (try p.table.resolve(v) == t) return param;
                    }
                }
                return fold.mapChildren(ts, t, p);
            }
        };

        /// Whether a bound in scope says that open `args` have the trait. As in `rigid`, it hides every impl.
        pub fn bounded(s: *Self, tr: Def, args: Term) anyerror!bool {
            const flags = s.ts.flags(args);
            if (!(flags.has_param or flags.has_alias or flags.has_placeholder)) return false;
            const found = try bounds.search(s, try s.traitGoal(tr, args), s.ts.items(args)[0].term()) orelse
                return false;
            return switch (found.status) {
                .yes => true,
                .no => false,
                .ambiguous => error.AmbiguousImpl,
                .overflow => error.SolverOverflow,
            };
        }

        pub fn selectImpl(s: *Self, tr: Def, args: Term) anyerror!?Instance {
            return s.selection(tr, args, .kept);
        }

        /// `ignored`: the caller asks for what the impl owes in its own way.
        pub fn selection(s: *Self, tr: Def, args: Term, debts: enum { kept, ignored }) anyerror!?Instance {
            const shared = !args.isLocal() and !s.env.isLocal();
            const key: u128 = if (shared) @bitCast(Pick.Key{
                .args = @intCast(@backingInt(args)),
                .env = @intCast(@backingInt(s.env)),
                .trait = tr,
                .home = if (s.table.home) |home| @backingInt(home) else 0,
                .scoped = s.table.home != null,
                .erased = s.table.erased,
                .intercrate = s.table.intercrate,
            }) else 0;
            const at = Pick.Table.at(key);
            if (shared) {
                if (s.cache.picks.get(key)) |hit| {
                    if (!hit.owes or debts == .ignored) {
                        s.cache.met(s.q, .picks, at);
                        s.regional = s.regional or hit.ignores;
                        return hit.inst;
                    }
                }
            }
            const making: Making = .start(s.q, s.cache);
            defer making.end();
            const outside = s.regional;
            s.regional = false;
            defer s.regional = s.regional or outside;
            const reads = s.closure_reads;
            const cycles = s.cycles;
            const owed = s.table.owed.items.len;
            const inst = try s.selected(tr, args);
            if (shared and
                reads == s.closure_reads and
                cycles == s.cycles and
                (inst == null or !inst.?.args.isLocal()))
            {
                s.cache.picks.put(key, .{
                    .inst = inst,
                    .ignores = s.regional,
                    .owes = s.table.owed.items.len != owed,
                });
                s.cache.made(s.q, .picks, at);
            }
            return inst;
        }

        fn selected(s: *Self, tr: Def, args: Term) anyerror!?Instance {
            var chosen: ?Instance = null;
            var refused: ?Result = null;
            var sole: ?Def = null;
            if (try s.choose(tr, args, false, .not, &chosen, &refused, &sole)) |r| switch (r.status) {
                .yes, .no => {},
                .ambiguous => return error.AmbiguousImpl,
                .overflow => return error.SolverOverflow,
            };
            return chosen;
        }

        fn integers(s: *Self, p: anytype, items: []const ty.Arg, g: Term) !?Result {
            const lang = s.q.langOf(p.trait) orelse return null;
            var subjects: [2]Term = undefined;
            const n = @min(items.len, 2);
            for (items[0..n], subjects[0..n]) |arg, *subject| subject.* = s.table.shallow(arg.term());
            const status = integer.decide(s.ts, lang, subjects[0..n]) orelse return null;
            if (status == .ambiguous) return ambiguous;
            return if ((status == .yes) == (p.polarity == .positive)) yes else no(g);
        }

        /// Whether a number can have the trait without an impl in the index: the language supplies some. Of those named
        /// here it supplies none. In `Left(2).as_ref()`, the variable of `2` never makes `Either` a pointer.
        fn supplies(lang: ?query.LangItem) bool {
            return switch (lang orelse return false) {
                .deref, .deref_mut, .index, .index_mut, .@"fn", .fn_mut, .fn_once, .iterator => false,
                else => true,
            };
        }

        fn openSelf(ts: ty.Types, t: Term, lang: ?query.LangItem) bool {
            return switch (ts.get(t)) {
                .infer => |v| v.kind == .general or supplies(lang),
                // The goal's aliases are rewritten by now, so a projection
                // without variables is one that nothing here defines. Its bounds
                // are all that anyone but its own function knows of an opaque
                // type, and there a variable stands for it.
                .alias => |x| x.kind != .opaque_ and t.isLocal(),
                else => false,
            };
        }

        /// Commits to the only impl that can still apply to an undecided goal.
        /// Its header fixes variables now; its conditions become goals.
        pub fn expand(s: *Self, input: Term, goals: *ArrayList(Term)) anyerror!?Expansion {
            return s.tryExpansion(input, goals, expandOnly);
        }

        fn tryExpansion(s: *Self, input: Term, goals: *ArrayList(Term), comptime attempt: anytype) anyerror!?Expansion {
            // A goal that stays undecided must not leave bindings: they would wake it forever.
            const before = s.table.snapshot();
            const had = goals.items.len;
            const found = attempt(s, try s.table.resolve(input), goals) catch |err| {
                s.table.rollback(before);
                return err;
            };
            if (found != null) {
                s.table.commit(before);
            } else {
                s.table.rollback(before);
                goals.shrinkRetainingCapacity(had);
            }
            return found;
        }

        /// Makes each associated type in `input` that waits for a variable a goal of its own, and `input`
        /// one about their values: more than one impl may fit it, while the parts still have one answer.
        /// False when nothing in it waits.
        pub fn split(s: *Self, input: Term, goals: *ArrayList(Term)) anyerror!bool {
            return try s.tryExpansion(input, goals, splitOnly) != null;
        }

        fn splitOnly(s: *Self, written: Term, goals: *ArrayList(Term)) anyerror!?Expansion {
            var kind = s.ts.get(written);
            const had = goals.items.len;
            switch (kind) {
                inline .is_trait, .is_projection => |*p| {
                    // A variable can stand for no lifetime of the goal's binder. `for<'a> F: FnMut<(&'a P::Output,)>`
                    // still gives up `P::Output`.
                    const escaping: relate.Escaping = if (p.regions != 0) .keep else .refuse;
                    if (s.ts.flags(p.args).has_alias) p.args = try s.spread(p.args, goals, escaping) orelse return null;
                    // `<T as Tr>::X == <(?A, ?B) as Tr>::X`, where T's bound gives no value.
                    if (@hasField(@TypeOf(p.*), "term") and s.ts.flags(p.term.term()).has_alias) {
                        const value = try s.spread(try s.ts.list(&.{p.term}), goals, escaping) orelse return null;
                        p.term = s.ts.items(value)[0];
                    }
                },
                else => return null,
            }
            if (goals.items.len == had) return null;
            try goals.append(s.table.a, try s.ts.make(kind));
            return .{};
        }

        /// Answers the projection `g`, whose value is `value`, for the type `expected`. Where an associated type there
        /// waits for a variable, the rest is compared first: in `Result<<?R as Role>::Final, Error<?R>>` it says what R
        /// is.
        pub fn says(s: *Self, g: Term, value: Term, expected: Term) anyerror!Result {
            var out = value;
            const known = try s.normalize(&out);
            if (known.status != .yes) return known;
            var goals: ArrayList(Term) = .empty;
            defer goals.deinit(s.table.a);
            var wanted = expected;
            const reduced = try s.normalize(&wanted);
            if (reduced.status == .ambiguous) {
                const list = try s.spread(try s.ts.list(&.{.of(.ty, expected)}), &goals, .refuse) orelse return reduced;
                wanted = s.ts.items(list)[0].term();
            } else if (reduced.status != .yes) return reduced;
            if (!try eq(s.table, out, wanted)) return no(g);
            var open = goals.items;
            while (open.len != 0) {
                var left: usize = 0;
                for (open) |goal| {
                    const r = try s.prove(try s.table.resolve(goal));
                    switch (r.status) {
                        .yes => {},
                        .ambiguous => {
                            open[left] = goal;
                            left += 1;
                        },
                        .no, .overflow => return r,
                    }
                }
                if (left == open.len) return ambiguous;
                open = open[0..left];
            }
            return yes;
        }

        /// The values of the associated types in a trait's arguments. Where one waits for a variable,
        /// puts a variable for each, and a goal for its value. Null when that cannot be said as a goal.
        fn spread(s: *Self, args: Term, goals: *ArrayList(Term), escaping: relate.Escaping) anyerror!?Term {
            // A known value tells the impls apart. What is left as written has no value here.
            var known = args;
            const reduced = s.normalize(&known) catch |err| switch (err) {
                error.EscapingAliasBinder => if (escaping == .keep) ambiguous else return null,
                error.UnevaluatedConstant => return null,
                else => return err,
            };
            switch (reduced.status) {
                .yes => return try s.table.resolve(known),
                .no, .overflow => return null,
                .ambiguous => {},
            }
            const aliases = &s.table.obligations;
            const mark = aliases.items.len;
            defer aliases.shrinkRetainingCapacity(mark);
            const out = relate.generalize(s.table, args, aliases, escaping) catch |err|
                return if (err == error.EscapingAliasBinder) null else err;
            for (aliases.items[mark..]) |o| {
                const k = s.ts.get(o.alias);
                if (k != .alias) return null;
                switch (k.alias.kind) {
                    .opaque_ => try s.table.bind(o.target, o.alias),
                    .projection => {
                        // One that waits for no variable has its value now. As a goal, `<T as Tr>::X` of a parameter
                        // would give itself back, and be parted again without end.
                        var value = o.alias;
                        if (!o.alias.isLocal() and (try s.normalize(&value)).status == .yes) {
                            try s.table.bind(o.target, value);
                        } else try goals.append(s.table.a, try s.valued(k.alias, o.target));
                    },
                    .inherent, .free => return null,
                }
            }
            return try s.table.resolve(out);
        }

        /// `.no` where a goal holds for no value of the associated types that it names:
        /// `W<<?S as Tr>::X>: Iterator` is false for a `W` that no impl names.
        fn refutes(s: *Self, goal: @FieldType(ty.Kind, "is_trait")) anyerror!Result {
            const snap = s.table.snapshot();
            defer s.table.rollback(snap);
            const regional = s.regional;
            defer s.regional = regional;
            const aliases = &s.table.obligations;
            const mark = aliases.items.len;
            defer aliases.shrinkRetainingCapacity(mark);
            var open = goal;
            open.args = relate.generalizeValues(s.table, goal.args, aliases, .refuse) catch |err|
                return if (err == error.EscapingAliasBinder) ambiguous else err;
            if (aliases.items.len == mark) return ambiguous;
            const outer = s.refuting;
            s.refuting = true;
            defer s.refuting = outer;
            return s.prove(try s.ts.make(.{ .is_trait = open }));
        }

        fn valued(s: *Self, alias: @FieldType(ty.Kind, "alias"), value: Term) !Term {
            return s.ts.make(.{ .is_projection = .{
                .regions = 0,
                .def = alias.def,
                .args = alias.args,
                .term = .of(.ty, value),
            } });
        }

        /// What a function item returns, as far as it is known: `str::parse` gives `Result<?F, <?F as FromStr>::Err>`,
        /// whose first part says what the second waits for.
        fn returned(s: *Self, p: @FieldType(ty.Kind, "is_projection"), goals: *ArrayList(Term)) anyerror!?Expansion {
            const self = s.ts.items(p.args)[0];
            if (p.term.sort != .ty or
                self.sort != .ty or
                s.ts.tag(self.term()) != .fn_def or
                s.q.langOf(p.def) != .fn_once_output)
            {
                return null;
            }
            const f = s.ts.get(self.term()).fn_def;
            const sig = s.ts.get(try s.asCompared(try fold.subst(s.ts, (try s.q.signature(f.def)).sig, f.args))).sig;
            const terms = s.ts.items(sig.tys);
            const value = terms[terms.len - 1].term();
            // A lifetime of the arguments has no name outside the call.
            if (s.ts.flags(value).has_region or s.ts.flags(p.term.term()).has_region) return null;
            const callable = s.q.parent(p.def) orelse return error.MissingProjectionParent;
            try goals.append(
                s.table.a,
                try s.ts.make(.{ .is_trait = .{
                    .trait = callable,
                    .args = p.args,
                    .regions = p.regions,
                    .constness = .not,
                    .polarity = .positive,
                } }),
            );
            return .{ .value = value, .expected = p.term.term() };
        }

        /// What the future gives can be the only word on its type: `|_| pending()` for an `AsyncFnOnce(A) -> B`.
        fn awaited(s: *Self, p: @FieldType(ty.Kind, "is_projection"), goals: *ArrayList(Term)) anyerror!?Expansion {
            const self = s.ts.items(p.args)[0];
            if (p.regions != 0 or
                p.term.sort != .ty or
                self.sort != .ty or
                s.q.langOf(p.def) != .async_fn_once_output)
            {
                return null;
            }
            const signature: query.Signature, const args = switch (s.ts.get(s.table.shallow(self.term()))) {
                .closure => |c| .{ (try s.closure(c.def)).signature, c.args },
                .fn_def => |f| .{ try s.q.signature(f.def), f.args },
                else => return null,
            };
            // Flow checks the binder's regions.
            const any = try s.table.a.alloc(Arg, signature.regions);
            defer s.table.a.free(any);
            @memset(any, .of(.region, .re_erased));
            const terms = s.ts.items(s.ts.get(try fold.open(
                s.ts,
                try s.asCompared(try fold.substErase(s.ts, signature.sig, args)),
                try s.ts.list(any),
            )).sig.tys);
            if (terms.len == 0) return error.InvalidSignature;
            const callable = s.q.parent(p.def) orelse return error.MissingProjectionParent;
            try goals.append(s.table.a, try s.ts.traitGoal(callable, p.args));
            try goals.append(s.table.a, try s.ts.make(.{ .is_projection = .{
                .regions = 0,
                .def = s.q.lang(.future_output) orelse return error.MissingFutureOutput,
                .args = try s.ts.list(&.{terms[terms.len - 1]}),
                .term = p.term,
            } }));
            return .{};
        }

        /// `for<'a> <PhantomData<?E> as Seed<'a>>::Value == T`: what the only impl says for any one
        /// lifetime names the variables. The goal itself stays, for all of them.
        fn expandBound(s: *Self, written: Term, goals: *ArrayList(Term)) anyerror!?Expansion {
            if (!written.isLocal()) return null;
            const before = try s.table.unknowns(written);
            const owed = s.table.owed.items.len;
            const had = goals.items.len;
            const found = try s.expandOnly(try instantiate(s, written, true), goals) orelse return null;
            if (found.value) |value| {
                // An associated type that waits, as in `fn(&mut C, C::Pixel)`, and every lifetime are for the goal
                // itself, which stays.
                const expected = try s.spread(try fold.erase(s.ts, found.expected), goals, .refuse) orelse return null;
                const actual = try s.spread(try fold.erase(s.ts, value), goals, .refuse) orelse return null;
                if (!try eq(s.table, expected, actual)) return null;
            }
            goals.shrinkRetainingCapacity(had);
            s.table.owed.shrinkRetainingCapacity(owed);
            const now = try s.table.resolve(written);
            // It comes back here while it is open, so each time has to leave fewer variables.
            if (try s.table.unknowns(now) >= before) return null;
            try goals.append(s.table.a, now);
            return .{};
        }

        fn expandOnly(solver: *Self, written: Term, goals: *ArrayList(Term)) anyerror!?Expansion {
            const terms = solver.ts;
            var goal = written;
            var kind = terms.get(goal);
            if (kind == .is_projection) if (try solver.returned(kind.is_projection, goals)) |found| return found;
            if (kind == .is_projection) if (try solver.awaited(kind.is_projection, goals)) |found| return found;
            switch (kind) {
                inline .is_trait, .is_projection => |predicate| if (predicate.regions != 0)
                    return solver.expandBound(written, goals),
                else => {},
            }
            const goal_trait = switch (kind) {
                .is_trait => |predicate| if (predicate.regions == 0 and
                    predicate.polarity == .positive and
                    predicate.constness == .not)
                    predicate.trait
                else
                    return null,
                .is_projection => |predicate| if (predicate.regions == 0 and predicate.term.sort == .ty)
                    solver.q.parent(predicate.def) orelse return error.MissingProjectionParent
                else
                    return null,
                else => return null,
            };
            if (solver.q.kind(goal_trait) != .trait) return null;
            const all = switch (kind) {
                inline .is_trait, .is_projection => |*predicate| blk: {
                    if (terms.flags(predicate.args).has_alias) {
                        predicate.args = try solver.spread(predicate.args, goals, .refuse) orelse return null;
                    }
                    break :blk predicate.args;
                },
                else => unreachable,
            };
            goal = try terms.make(kind);
            const items = terms.items(all);
            const self = items[0].term();
            if (terms.tag(self) != .infer) {
                if (try bounds.pending(solver, goal, self)) |found| {
                    if (solver.sensitive(goal)) try solver.oweGoal(goal, true);
                    return found;
                }
            }
            // A function has one signature, so what its aliases wait for does not matter.
            if (terms.tag(self) == .fn_def) {
                if (solver.q.langOf(goal_trait)) |lang| {
                    if (lang == .@"fn" or lang == .fn_mut or lang == .fn_once) {
                        const f = terms.get(self).fn_def;
                        const sig = try solver.q.signature(f.def);
                        // Flow checks the binder's regions.
                        const any = try solver.table.a.alloc(Arg, sig.regions);
                        defer solver.table.a.free(any);
                        @memset(any, .of(.region, .re_erased));
                        const raw = terms.get(try fold.open(
                            terms,
                            try fold.substErase(terms, sig.sig, f.args),
                            try terms.list(any),
                        )).sig;
                        if (raw.flags.is_unsafe or raw.flags.variadic) return null;
                        const tys = terms.items(raw.tys);
                        if (tys.len == 0) return error.InvalidSignature;
                        if (solver.sensitive(goal)) try solver.oweGoal(goal, true);
                        if (kind == .is_projection) {
                            return .{ .value = tys[tys.len - 1].term(), .expected = kind.is_projection.term.term() };
                        }
                        return .{
                            .value = try terms.make(.{ .tuple = .{ .elems = try terms.list(tys[0 .. tys.len - 1]) } }),
                            .expected = items[1].term(),
                        };
                    }
                }
            }
            switch (terms.tag(self)) {
                .param, .placeholder => return null,
                // What the object lists comes first, below. Besides, `impl AsRef<A> for dyn Tr` is an impl like any.
                .dynamic => if (solver.q.langOf(goal_trait) != null) return null,
                // Only an impl for all types fits one, and its own bounds come first, below.
                .alias => if (terms.field(self, .alias, .kind) != .opaque_ or
                    solver.q.langOf(goal_trait) != null and solver.q.langOf(goal_trait) != .unsize) return null,
                .adt => {},
                // `n + x` with `x: u32` fits one impl, so a literal's `n` is that u32 and not
                // the default. The language's own impls for `uN` take `uN` alone. `&0 as &dyn Tr` asks
                // for `Tr`, which one integer type may have.
                .infer => {
                    if (terms.field(self, .infer, .kind) == .general) return null;
                    if (solver.q.langOf(goal_trait)) |lang| {
                        if (lang != .unsize and
                            (items.len < 2 or
                                terms.flags(items[1].term()).has_infer or
                                terms.tag(items[1].term()) == .arbitrary_int))
                        {
                            return null;
                        }
                    }
                },
                // The language supplies impls that the index does not list.
                else => |tag| if (solver.q.langOf(goal_trait)) |lang| switch (lang) {
                    .unsize, .index, .index_mut, .eq, .partial_ord => {},
                    // Of these only a coroutine has it without an impl.
                    .iterator => if (tag == .coroutine or tag == .coroutine_closure) return null,
                    .deref,
                    .add,
                    .sub,
                    .mul,
                    .div,
                    .rem,
                    .bitand,
                    .bitor,
                    .bitxor,
                    .shl,
                    .shr,
                    => if (tag != .ref) return null,
                    .add_assign,
                    .sub_assign,
                    .mul_assign,
                    .div_assign,
                    .rem_assign,
                    .bitand_assign,
                    .bitor_assign,
                    .bitxor_assign,
                    .shl_assign,
                    .shr_assign,
                    => if (tag != .ref) return null,
                    else => return null,
                },
            }
            const flags = (try solver.q.trait(goal_trait)).flags;
            if (flags.auto or flags.specialization or flags.marker) return null;
            solver.remaining = solver.goal_limit * branching;
            {
                const probe = solver.table.snapshot();
                defer solver.table.rollback(probe);
                if (try bounds.search(solver, goal, self) != null) return null;
                // A bound hides the impl from the trait's items too: see `rigid`.
                if (kind == .is_projection and
                    try bounds.search(
                        solver,
                        try solver.traitGoal(goal_trait, try query.front(solver.q, terms, goal_trait, all)),
                        self,
                    ) != null)
                {
                    return null;
                }
            }
            if (solver.q.langOf(goal_trait) == .unsize) {
                const target = terms.get(items[1].term());
                const from = terms.get(self);
                if (from == .adt and target == .adt and from.adt.def == target.adt.def) {
                    try goals.append(
                        solver.table.a,
                        try builtin.unsizeStruct(solver, goal_trait, from.adt, target.adt) orelse return null,
                    );
                    if (solver.sensitive(goal)) try solver.oweGoal(goal, true);
                    return .{};
                }
                if (target != .dynamic or target.dynamic.region != Term.re_erased) return null;
                try goals.append(
                    solver.table.a,
                    try solver.traitGoal(
                        solver.q.lang(.sized) orelse return error.MissingSized,
                        try terms.list(&.{items[0]}),
                    ),
                );
                for (terms.items(target.dynamic.preds)) |predicate| {
                    try goals.append(
                        solver.table.a,
                        try bounds.existential(solver, self, predicate.term(), target.dynamic.regions),
                    );
                }
                return .{};
            }
            const args = try query.front(solver.q, terms, goal_trait, all);
            var only: ?Def = null;
            // What all impls that can still apply say of each argument. The right one is among them,
            // whether they specialize one another or not.
            var shared: ArrayList(?Term) = .empty;
            defer shared.deinit(solver.table.a);
            var many = false;
            var it = solver.q.implsOf(solver.table.home, goal_trait, query.SelfKey.of(terms, self));
            it.want = .of(solver.table, args);
            while (it.next()) |impl_id| {
                const header = (try solver.q.impl(impl_id)).trait orelse return error.InherentInTraitIndex;
                if (header.def != goal_trait) continue;
                it.learn(.of(solver.table, header.args));
                const probe = solver.table.snapshot();
                defer solver.table.rollback(probe);
                switch ((try solver.apply(impl_id, args, .not)).result.status) {
                    .no => continue,
                    .overflow => return null,
                    .yes, .ambiguous => {},
                }
                if (header.polarity != .positive) return null;
                many = only != null;
                // The trait goal beside a projection learns the same.
                if (many and kind != .is_trait) return null;
                only = impl_id;
                var left = false;
                for (terms.items(args), 0..) |arg, i| {
                    const now = try solver.table.resolve(arg.term());
                    // The trial's own variables end with it.
                    const said: ?Term = if (!arg.term().isLocal() or now.isLocal()) null else now;
                    if (!many) {
                        try shared.append(solver.table.a, said);
                    } else if (shared.items[i] != said) {
                        shared.items[i] = null;
                    }
                    left = left or shared.items[i] != null;
                }
                if (many and !left) return null;
            }
            const impl_id = only orelse return null;
            if (many) {
                // `Vec<T>: SpecExtend<?E, IntoIter<T>>`: each impl says that ?E is T. The goal itself
                // stays, and a variable is gone, so this ends.
                for (terms.items(args), shared.items) |arg, said| {
                    if (said) |t| {
                        if (!try eq(solver.table, arg.term(), t)) return null;
                    }
                }
                try goals.append(solver.table.a, try solver.table.resolve(goal));
                return .{};
            }
            const imp = try solver.q.impl(impl_id);
            if (kind == .is_projection and
                !imp.settles(solver.q, impl_id, imp.provides(solver.q, kind.is_projection.def)))
            {
                return null;
            }
            const head = try solver.instance(impl_id, args, goals);
            if (head.result.status != .yes) return null;
            const vars = head.args;
            try solver.oweHeader(impl_id, imp.trait.?.args, vars);
            // The caller compares a projection's value.
            if (kind == .is_projection or !(try solver.q.impl(impl_id)).trait.?.any_lifetimes) {
                if (solver.sensitive(goal)) try solver.oweGoal(goal, true);
            }
            for (try solver.q.predicates(impl_id), 0..) |predicate, i| {
                if (outlives.is(terms, predicate)) {
                    try solver.owe(impl_id, i, predicate, vars);
                    continue;
                }
                var k = terms.get(try fold.subst(terms, predicate, vars));
                if (k == .is_trait and k.is_trait.constness == .maybe) k.is_trait.constness = .not;
                try goals.append(solver.table.a, try terms.make(k));
            }
            if (kind == .is_trait) return .{};
            const predicate = kind.is_projection;
            const item = imp.provides(solver.q, predicate.def);
            const subst = if (item != null)
                try concat(terms, terms.items(vars), items[terms.items(args).len..])
            else
                all;
            if (item) |own| if (items.len > terms.items(args).len) try solver.oweItem(own, subst);
            return .{
                .value = try fold.subst(terms, try solver.q.typeOf(item orelse predicate.def), subst),
                .expected = predicate.term.term(),
            };
        }

        /// The item that `child` leaves out and the impl it specializes has,
        /// with that impl's arguments. It comes before the trait's default.
        pub fn inherited(s: *Self, tr: Def, args: Term, child: Def, item: Def) anyerror!?Instance {
            const key = query.SelfKey.of(s.ts, s.ts.items(args)[0].term());
            var it = s.q.implsOf(s.table.home, tr, key);
            var found: ?Instance = null;
            var parent: ?Def = null;
            while (it.next()) |id| {
                if (id == child) continue;
                const imp = try s.q.impl(id);
                if (!imp.has_defaults) continue;
                const member = imp.provides(s.q, item) orelse continue;
                const snap = s.table.snapshot();
                defer s.table.rollback(snap);
                const a = try s.apply(id, args, .not);
                switch (a.result.status) {
                    .no => continue,
                    .yes => {},
                    .ambiguous => return error.AmbiguousImpl,
                    .overflow => return error.SolverOverflow,
                }
                if (parent) |old| {
                    // The nearest one that has the item.
                    if (try s.finer(old, id)) continue;
                    if (!try s.finer(id, old)) return error.AmbiguousImpl;
                }
                found = .{ .def = member, .args = a.args };
                parent = id;
            }
            // The variables of the search are gone.
            if (found) |*f| {
                if (f.args.isLocal()) {
                    f.args = (try s.apply(parent.?, args, .not)).args;
                }
            }
            return found;
        }

        /// Whether `child` specializes `parent`, as the impls declare it.
        fn finer(s: *Self, child: Def, parent: Def) anyerror!bool {
            if (comptime !@hasField(@TypeOf(s.q.*), "db")) return false;
            if (!(try s.q.impl(parent)).has_defaults) return false;
            const key = @as(u64, child.raw()) << 32 | parent.raw();
            if (s.cache.orders.get(key)) |known| {
                s.cache.met(s.q, .orders, Orders.at(key));
                return known;
            }
            const making: Making = .start(s.q, s.cache);
            defer making.end();
            var pair: specialize.Pair = .{ .child = child, .parent = parent, .above = s.ordering };
            if (pair.asked()) return false;
            const answer = try specialize.order(s.table.a, s.ts.global, s.q, &pair);
            if (answer != .unknown and !pair.cut) {
                s.cache.orders.put(key, answer == .yes);
                s.cache.made(s.q, .orders, Orders.at(key));
            }
            return answer == .yes;
        }

        /// Whether the impl applies to `args` whatever their variables turn out to be.
        fn covers(s: *Self, id: Def, args: Term, constness: ty.Constness) anyerror!bool {
            const before = try s.renamed(args);
            const probe = s.table.snapshot();
            defer s.table.rollback(probe);
            return (try s.apply(id, args, constness)).result.status == .yes and try s.renamed(args) == before;
        }

        fn renamed(s: *Self, args: Term) anyerror!Term {
            var names: Canonical = .{ .ts = s.ts };
            defer names.ids.deinit(s.ts.allocator());
            return names.visit(try s.table.resolve(args));
        }

        fn choose(
            s: *Self,
            tr: Def,
            args: Term,
            neg: bool,
            constness: ty.Constness,
            out: *?Instance,
            refused: *?Result,
            sole: *?Def,
        ) anyerror!?Result {
            const self = s.ts.items(args)[0].term();
            // A rigid parameter or alias can match only blanket impls: `match.header` refuses any other
            // self type. Inference variables still need the unrestricted iterator.
            var it = if (comptime @hasField(@TypeOf(s.q.*), "db")) switch (s.ts.tag(self)) {
                .param, .placeholder, .alias => s.q.blanketImpls(s.table.home, tr),
                else => s.q.implsOf(s.table.home, tr, query.SelfKey.of(s.ts, self)),
            } else s.q.implsOf(s.table.home, tr, query.SelfKey.of(s.ts, self));
            it.want = .of(s.table, args);
            var best: ?Instance = null;
            var contested = false;
            var indebted = false;
            var uncertain = false;
            var open: ?Def = null;
            var several = false;
            var barred = false;
            var written: ?Result = null;
            const reads = s.closure_reads;
            // The last impl that fits stays applied until another is tried: to try the only one and
            // then apply it doubles the work with every level of nesting.
            var held: ?infer.Snapshot = null;
            defer if (held) |h| s.table.rollback(h);
            while (it.next()) |id| {
                const imp = try s.q.impl(id);
                const header = imp.trait orelse return error.InherentInTraitIndex;
                if (header.def != tr) continue;
                if (constness != .not and header.constness != .const_) continue;
                it.learn(.of(s.table, header.args));
                if (held) |h| s.table.rollback(h);
                held = null;
                const probe = s.table.snapshot();
                var keep = false;
                defer if (keep) {
                    held = probe;
                } else s.table.rollback(probe);
                const regional = s.regional;
                const opposed = (header.polarity == .negative) != neg;
                const asked: ?Term = if (opposed and args.isLocal()) try s.renamed(args) else null;
                const a = try s.apply(id, args, constness);
                switch (a.result.status) {
                    .no => {
                        // It fails whatever the lifetimes are.
                        s.regional = regional;
                        if (a.result.failed != null) {
                            refused.* = a.result;
                            // A conditional impl on this type sets the conditions
                            // for the operation. A blanket for T does not.
                            if (comptime @hasDecl(@TypeOf(s.q.*), "recipe")) {
                                const target = s.ts.get(imp.self);
                                if (!opposed and !neg and target == .adt and s.q.recipe(tr, target.adt.def) != null)
                                    written = a.result;
                            }
                        }
                        continue;
                    },
                    .overflow => return a.result,
                    .ambiguous => {
                        // A negative impl never proves the goal. For an auto trait it may turn off the
                        // structural rule.
                        if (!opposed or (try s.q.trait(tr)).flags.auto) uncertain = true;
                        several = open != null;
                        open = id;
                        continue;
                    },
                    .yes => {},
                }
                // `impl<T> !Iterator for [T]` refuses `[?T]` whatever ?T is. `impl !Iterator for [u8]`
                // leaves it to the other impls.
                if (opposed) {
                    if (asked == null or try s.renamed(args) == asked.?) return no(try s.traitGoal(tr, args));
                    if ((try s.q.trait(tr)).flags.auto) uncertain = true;
                    barred = true;
                    continue;
                }
                if (best) |old| {
                    // Two impls that fit known arguments overlap, which only a specialization may.
                    const decided = !args.isLocal() and (try s.q.impl(old.def)).has_defaults != imp.has_defaults;
                    contested = true;
                    if (if (decided) imp.has_defaults else try s.finer(old.def, id)) continue;
                    if (!decided and !try s.finer(id, old.def)) {
                        if (args.isLocal() or !(try s.q.trait(tr)).flags.marker) return ambiguous;
                        continue;
                    }
                }
                best = .{ .def = id, .args = a.args };
                keep = !contested;
                indebted = s.table.owed.items.len != probe.owed;
            }
            if (uncertain and best == null and !several and !barred) sole.* = open;
            if (uncertain or barred and best != null) return ambiguous;
            var inst = best orelse return written;
            // A variable can still take a value that only the general impl covers.
            if (contested and args.isLocal() and !try s.covers(inst.def, args, constness)) return ambiguous;
            // Every trial was undone, and with it what one taught about a closure's signature.
            if (indebted or reads != s.closure_reads or args.isLocal() or inst.args.isLocal() or s.env.isLocal()) {
                if (held) |h| {
                    held = null;
                    s.table.commit(h);
                } else {
                    const a = try s.apply(inst.def, args, constness);
                    if (a.result.status != .yes) return a.result;
                    inst.args = a.args;
                }
            }
            out.* = inst;
            return yes;
        }

        fn apply(s: *Self, id: Def, args: Term, constness: ty.Constness) anyerror!Attempt {
            // `impl<F: Fn(T) -> U, U: P> D<T> for W<F, U::X>`: only a condition says what U is, so
            // an alias of the header that has no value yet is one more condition.
            var open: ArrayList(Term) = .empty;
            defer open.deinit(s.table.a);
            const head = try s.instance(id, args, &open);
            if (head.result.status != .yes and head.result.status != .ambiguous) return head;
            const out = try s.conditions(id, head.args, constness, open.items);
            if (out.result.status == .yes and head.result.status != .yes) return head;
            if (out.result.status == .yes) try s.oweHeader(id, (try s.q.impl(id)).trait.?.args, out.args);
            return out;
        }

        /// The impl's arguments once its header matches. An associated type in the header whose
        /// value is not known yet becomes a goal. Ambiguous when another alias has none.
        fn instance(s: *Self, id: Def, args: Term, goals: *ArrayList(Term)) anyerror!Attempt {
            const refuted: Attempt = .{ .result = .{ .status = .no } };
            const imp = try s.q.impl(id);
            const pattern = imp.trait.?.args;
            const gen = try s.q.generics(id);
            const n = gen.count();
            var small: [16]?Arg = undefined;
            const bound = if (n <= small.len) small[0..n] else try s.table.a.alloc(?Arg, n);
            defer if (n > small.len) s.table.a.free(bound);
            @memset(bound, null);
            const answer = match.header(s.table, pattern, args, bound);
            if (answer == .no) return refuted;
            if (answer == .unsure) @memset(bound, null);
            var full: [16]Arg = undefined;
            const all = if (n <= full.len) full[0..n] else try s.table.a.alloc(Arg, n);
            defer if (n > full.len) s.table.a.free(all);
            // A parameter that the header leaves open is settled by a condition.
            for (all, bound, 0..) |*v, b, i| v.* = b orelse blk: {
                const sort = gen.at(@intCast(i)).sort;
                break :blk .of(sort, try s.table.fresh(sort, .general));
            };
            const vars = try s.ts.list(all);
            if (answer != .unsure) return .{ .result = yes, .args = vars };
            const own = if (s.cache.reveal != null)
                try fold.forCode(s.ts, pattern)
            else if (s.table.erased)
                try fold.eraseStatic(s.ts, pattern)
            else
                pattern;
            const header = try fold.subst(s.ts, own, vars);
            if (!s.ts.flags(header).has_alias) {
                return if (try eq(s.table, header, args)) .{ .result = yes, .args = vars } else refuted;
            }
            // In `impl<S: Tr> D<H<S>> for M<S::X>` the second argument says what S is, and `[T; 4 - 1]`
            // has to be computed. So the aliases are compared once everything around them has matched.
            const aliases = &s.table.obligations;
            const mark = aliases.items.len;
            defer aliases.shrinkRetainingCapacity(mark);
            const shape = relate.generalize(s.table, header, aliases, .refuse) catch |err| known_first: {
                if (err != error.EscapingAliasBinder) return err;
                // `impl Tr for for<'a> fn(&'a u8) -> <u8 as P<'a>>::X`: this value is needed before anything matches.
                var known = header;
                const reduced = try s.normalize(&known);
                if (reduced.status == .ambiguous) return err;
                if (reduced.status != .yes) return .{ .result = reduced };
                break :known_first try relate.generalize(s.table, known, aliases, .keep);
            };
            if (!try eq(s.table, shape, args)) return refuted;
            var undecided = false;
            // Normalizing can relocate the shared buffer.
            for (mark..aliases.items.len) |i| {
                const alias = aliases.items[i];
                var value = try s.table.resolve(alias.alias);
                if (value == try s.table.resolve(alias.target)) continue;
                value = try s.asCompared(value);
                const reduced = try s.normalize(&value);
                switch (reduced.status) {
                    .yes => if (!try eq(s.table, value, alias.target)) return refuted,
                    .ambiguous => {
                        const k = s.ts.get(try s.table.resolve(alias.alias));
                        if (k == .alias and k.alias.kind == .projection) {
                            try goals.append(s.table.a, try s.valued(k.alias, alias.target));
                        } else undecided = true;
                    },
                    .no, .overflow => return .{ .result = reduced },
                }
            }
            return .{ .result = if (undecided) ambiguous else yes, .args = vars };
        }

        fn conditions(s: *Self, id: Def, vars: Term, constness: ty.Constness, more: []const Term) anyerror!Attempt {
            const own = try s.q.predicates(id);
            const predicates = if (more.len == 0) own else try std.mem.concat(s.table.a, Term, &.{ own, more });
            defer if (more.len != 0) s.table.a.free(predicates);
            // A later projection can constrain an earlier obligation. Revisit
            // only stalled predicates while the set of answers grows.
            var inline_goals: [16]Term = undefined;
            const pending = if (predicates.len <= inline_goals.len)
                inline_goals[0..predicates.len]
            else
                try s.table.a.alloc(Term, predicates.len);
            defer if (predicates.len > inline_goals.len) s.table.a.free(pending);
            var goals: []const Term = predicates;
            var owes = false;
            while (goals.len != 0) {
                var stalled: usize = 0;
                for (goals) |p| {
                    if (outlives.is(s.ts, p)) {
                        owes = true;
                        continue;
                    }
                    // Only a goal from the header names variables, and it has the arguments in it already.
                    const known = try s.table.resolve(vars);
                    var goal = try s.asCompared(if (p.isLocal())
                        try s.table.resolve(p)
                    else
                        try fold.subst(s.ts, p, known));
                    var k = s.ts.get(goal);
                    if (k == .is_trait and k.is_trait.constness == .maybe) {
                        k.is_trait.constness = constness;
                        goal = try s.ts.make(k);
                    }
                    const r = try s.prove(goal);
                    switch (r.status) {
                        .yes => {},
                        .ambiguous => {
                            pending[stalled] = p;
                            stalled += 1;
                        },
                        .no, .overflow => return .{ .result = r },
                    }
                }
                if (stalled == goals.len) return .{ .result = ambiguous };
                goals = pending[0..stalled];
            }
            const args = try s.table.resolve(vars);
            if (owes) for (own, 0..) |p, i| if (outlives.is(s.ts, p)) try s.owe(id, i, p, args);
            // `T: 'a` alone never binds 'a. Left free, it would make a settled impl look undecided.
            return .{ .result = yes, .args = try s.asCompared(args) };
        }
    };
}

test {
    _ = integer;
    _ = @import("world.zig");
}
