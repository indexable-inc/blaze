//! Share Cache only within one immutable query session.
const std = @import("std");
const IdMap = @import("../../map.zig").Map;
const ty = @import("../ty.zig");
const witness = @import("../../ext/types/witness.zig");
const scope = @import("../../body/check/scope.zig");
const Def = @import("../../ids.zig").Def;
const query = @import("../query.zig");
const infer = @import("../infer.zig");
const fold = @import("../fold.zig");
const relate = @import("../relate.zig");
const match = @import("../match.zig");
const outlives = @import("../outlives.zig");
const eq = relate.eq;
const bounds = @import("bounds.zig");
const builtin = @import("builtin.zig");
pub const constItem = builtin.constItem;
const integer = @import("integer.zig");
const Term = ty.Term;
const Arg = ty.Arg;
pub const Status = enum { yes, no, ambiguous, overflow };
pub const Result = struct { status: Status, failed: ?Term = null };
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
    busy: std.atomic.Value(bool) = .init(false),
    key: u64 = 0,
    value: Term = .err,

    fn get(slot: *Normal, key: u64) ?struct { value: Term, regional: bool } {
        if (slot.busy.cmpxchgStrong(false, true, .acquire, .monotonic) != null) return null;
        defer slot.busy.store(false, .release);
        return if (slot.key & ~regional_bit == key) .{ .value = slot.value, .regional = slot.key & regional_bit != 0 } else null;
    }
    fn put(slot: *Normal, key: u64, value: Term) void {
        if (slot.busy.cmpxchgStrong(false, true, .acquire, .monotonic) != null) return;
        defer slot.busy.store(false, .release);
        slot.key = key;
        slot.value = value;
    }
};
/// How each nominal type uses its parameters, two bits each.
const Variance = struct {
    const Slot = struct { busy: std.atomic.Value(bool) = .init(false), key: u32 = std.math.maxInt(u32), bits: u64 = 0 };
    slots: [512]Slot = @splat(.{}),
    fn take(v: *Variance, def: u32) ?*Slot {
        const slot = &v.slots[(def *% 0x9e3779b9) >> 23];
        return if (slot.busy.cmpxchgStrong(false, true, .acquire, .monotonic) == null) slot else null;
    }
    pub fn get(v: *Variance, def: u32) ?u64 {
        const slot = v.take(def) orelse return null;
        defer slot.busy.store(false, .release);
        return if (slot.key == def) slot.bits else null;
    }
    pub fn put(v: *Variance, def: u32, bits: u64) void {
        const slot = v.take(def) orelse return;
        defer slot.busy.store(false, .release);
        slot.key = def;
        slot.bits = bits;
    }
};
pub const Cache = struct {
    variance: Variance = .{},
    normalizations: if (@import("builtin").is_test) std.atomic.Value(usize) else void = if (@import("builtin").is_test) .init(0) else {},
    forms: [1024]Normal = @splat(.{}),
    evaluations: if (@import("builtin").is_test) std.atomic.Value(usize) else void = if (@import("builtin").is_test) .init(0) else {},
    slots: [4096]std.atomic.Value(u64) = @splat(.init(0)),
    fn slot(c: *Cache, k: u64) *std.atomic.Value(u64) {
        return &c.slots[(k *% 0x9e3779b97f4a7c15) >> 52];
    }
};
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
            for (buf[0..p.regions], 0..) |*v, i| v.* = .of(.region, if (rigid) try s.ts.make(.{ .re_placeholder = .{ .universe = u, .index = @intCast(i) } }) else try s.table.fresh(.region, .general));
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
const Instance = struct { def: Def, args: Term };
const Attempt = struct { result: Result, args: Term = .no_args };
const Frame = struct { key: Term, co: bool };
const Canonical = struct {
    ts: ty.Types,
    ids: IdMap(Term, Term) = .empty,
    small: [8]struct { Term, Term } = undefined,
    used: usize = 0,
    count: u32 = 0,
    pub fn visit(c: *Canonical, t: Term) anyerror!Term {
        if (!c.ts.flags(t).has_infer) return t;
        for (c.small[0..c.used]) |pair| if (pair[0] == t) return pair[1];
        if (c.ids.get(t)) |v| return v;
        var k = c.ts.get(t);
        const value = switch (k) {
            inline .infer, .re_infer, .ct_infer => |*v| blk: {
                v.id = c.count;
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
/// The value of the selected impl's associated type, and what it must equal.
pub const Expansion = struct { value: ?Term = null, expected: Term = .err };
pub fn Solver(comptime Q: type) type {
    return struct {
        const Self = @This();
        ts: ty.Types,
        q: Q,
        table: *infer.Table,
        cache: *Cache,
        env: Term,
        stack: [96]Frame = undefined,
        depth: usize = 0,
        // Branching searches can exhaust work long before exhausting stack.
        goal_limit: usize = 8192,
        remaining: usize = 0,
        cycles: usize = 0,
        closure_reads: usize = 0,
        trace: ?*scope.Trace = null,
        /// Whether the goals proved so far compared types whose lifetimes this
        /// table does not know. Kept with each cached answer. The root goal
        /// then owes itself, so no caller can take the answer for a full proof.
        regional: bool = false,
        /// Set by `evaluate` as it returns: this goal's own step ignored no lifetime.
        uniform: bool = false,
        pub fn init(q: Q, table: *infer.Table, cache: *Cache, env: Term) Self {
            return .{ .ts = table.ts, .q = q, .table = table, .cache = cache, .env = env };
        }
        pub fn closure(s: *Self, d: Def) !query.Callable {
            // Even a global closure id can hide local inference variables.
            s.closure_reads +%= 1;
            return s.table.closures.get(d) orelse try s.q.callable(d);
        }
        pub fn require(s: *Self, tr: Def, t: Term) anyerror!Result {
            return s.prove(try s.traitGoal(tr, try s.ts.list(&.{.of(.ty, t)})));
        }
        pub fn traitGoal(s: *Self, tr: Def, args: Term) !Term {
            return s.ts.make(.{ .is_trait = .{ .trait = tr, .args = args, .regions = 0, .constness = .not, .polarity = .positive } });
        }
        pub fn object(s: *Self, t: Term, target: Term) anyerror!Result {
            return bounds.object(s, t, target);
        }
        // Only for speculative selection. A hit cannot replay variable bindings.
        pub fn mayApply(s: *Self, input: Term, local: *IdMap(Term, bool)) anyerror!bool {
            const g = try s.table.resolve(input);
            const global = !g.isLocal() and !s.env.isLocal();
            const reusable = !global and !s.env.isLocal() and s.table.universe == 0;
            var canonical: Canonical = .{ .ts = s.ts };
            defer canonical.ids.deinit(s.ts.allocator());
            const key = if (reusable and s.ts.flags(g).has_infer) try canonical.visit(g) else g;
            const negative = (1 << 61) | (@as(u64, @backingInt(s.env)) << 30) | @backingInt(g);
            if (global and s.cache.slot(negative).load(.monotonic) == negative) return false;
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
                    if (!ok and result.failed != g) s.cache.slot(negative).store(negative, .monotonic);
                } else if (reusable) try local.put(s.table.a, key, ok);
            }
            return ok;
        }
        pub fn prove(s: *Self, input: Term) anyerror!Result {
            const result = try s.search(input);
            if (s.depth != 0 or s.table.loops.items.items.len == 0) return result;
            return switch (result.status) {
                .yes, .overflow => result,
                .no, .ambiguous => {
                    const other = try @import("../members.zig").prove(s, input) orelse return result;
                    if (other.status == .yes and s.sensitive(input)) try s.oweGoal(input, true);
                    return other;
                },
            };
        }
        fn search(s: *Self, input: Term) anyerror!Result {
            const g = if (input.isLocal()) try s.table.resolve(input) else input;
            const global = !g.isLocal() and !s.env.isLocal() and s.trace == null;
            const k = (1 << 62) | (@as(u64, @backingInt(s.env)) << 30) | @backingInt(g);
            const rejected = k | (1 << 63);
            if (global) {
                const hit = s.cache.slot(k).load(.monotonic);
                if (hit == k or hit == k | regional_bit) {
                    if (hit != k) try s.ignored(g);
                    return yes;
                }
                if (hit == rejected) return no(g);
            }
            if (s.depth == 0) s.remaining = s.goal_limit;
            if (s.depth == s.stack.len or s.remaining == 0) return overflow(g);
            s.remaining -= 1;
            const key = if (s.ts.flags(g).has_infer) blk: {
                var c: Canonical = .{ .ts = s.ts };
                defer c.ids.deinit(s.ts.allocator());
                break :blk try c.visit(g);
            } else g;
            const co = switch (s.ts.get(g)) {
                .is_trait => |p| blk: {
                    const f = (try s.q.trait(p.trait)).flags;
                    break :blk p.polarity == .positive and (f.auto or f.coinductive);
                },
                else => false,
            };
            var all = co;
            var i = s.depth;
            while (i > 0) {
                i -= 1;
                all = all and s.stack[i].co;
                if (s.stack[i].key == key) {
                    s.cycles +%= 1;
                    return if (all and !g.isLocal() and !s.env.isLocal()) yes else ambiguous;
                }
            }
            const reads = s.closure_reads;
            const before = s.cycles;
            s.stack[s.depth] = .{ .key = key, .co = co };
            s.depth += 1;
            defer s.depth -= 1;
            const snap = s.table.snapshot();
            errdefer s.table.rollback(snap);
            if (comptime @import("builtin").is_test) if (s.depth == 1) {
                _ = s.cache.evaluations.fetchAdd(1, .monotonic);
            };
            const outside = s.regional;
            s.regional = false;
            s.uniform = false;
            defer s.regional = s.regional or outside;
            var result = s.evaluate(g) catch |err| switch (err) {
                error.InferenceOverflow, error.FoldOverflow, error.BinderOverflow => overflow(g),
                else => return err,
            };
            const inner = s.regional;
            const regional = result.status == .yes and (inner or (!s.uniform and s.sensitive(g)));
            s.regional = regional;
            const independent = reads == s.closure_reads;
            // The cache has no room for a debt, so a proof that owes one runs again.
            const indebted = s.table.owed.items.len != snap.owed;
            if (independent and !indebted and result.status == .yes) {
                // Only the fixed point at the root can publish provisional successes.
                if (global and (before == s.cycles or s.depth == 1)) s.cache.slot(k).store(if (regional) k | regional_bit else k, .monotonic);
            }
            if (global and independent and before == s.cycles and result.status == .no and result.failed == g)
                s.cache.slot(k).store(rejected, .monotonic);
            if ((global and independent) or result.status != .yes) {
                if (result.failed) |f| {
                    if (f.isLocal()) result.failed = g;
                }
                if (indebted and result.status == .yes) try s.keepOwed(snap) else s.table.rollback(snap);
            } else s.table.commit(snap);
            if (regional and s.depth == 1) try s.oweGoal(g, !inner);
            return result;
        }
        fn ignored(s: *Self, g: Term) !void {
            s.regional = true;
            if (s.depth == 0) try s.oweGoal(g, false);
        }
        /// `goal` holds only if its lifetimes agree, which the table's owner has to show.
        /// `alone`: no other goal of its proof ignored one.
        pub fn oweGoal(s: *Self, goal: Term, alone: bool) !void {
            if (s.table.erased) try s.table.owed.append(s.table.a, .{ .open = alone and !outlives.mentions(s.ts, goal), .def = .none, .need = .{ .goal = goal }, .args = .no_args });
        }
        /// Whether the answer to `g` can depend on lifetimes.
        fn sensitive(s: *Self, g: Term) bool {
            const k = s.ts.get(g);
            // Learning a projection's value compares nothing with it.
            if (k == .is_projection and s.ts.tag(k.is_projection.term.term()) == .infer)
                return s.ts.flags(k.is_projection.args).has_infer or outlives.mentions(s.ts, k.is_projection.args);
            // A variable can still become a type with lifetimes.
            if (!s.ts.flags(g).has_infer and !outlives.mentions(s.ts, g)) return false;
            return switch (k) {
                .is_trait => |p| !outlives.indifferent(s.q.langOf(p.trait)),
                .is_projection => true,
                else => false,
            };
        }
        /// An impl whose header takes any lifetimes. What its conditions ignore, they say themselves.
        fn takesAny(s: *Self, id: Def) !bool {
            var seen: outlives.Repeats = .{ .ts = s.ts };
            defer seen.seen.deinit(s.ts.allocator());
            _ = try seen.visit((try s.q.impl(id)).trait.?.args);
            return !seen.sensitive;
        }
        /// Forget a finished proof's variables, but not what it owes.
        fn keepOwed(s: *Self, snap: infer.Snapshot) !void {
            const a = s.table.a;
            const kept = try a.dupe(outlives.Owed, s.table.owed.items[snap.owed..]);
            defer a.free(kept);
            for (kept) |*o| {
                inline for (.{ "args", "subject" }) |name| {
                    const v = &@field(o, name);
                    v.* = try s.table.resolve(v.*);
                    // Only a region can stay free here, and then any region will do.
                    if (s.ts.flags(v.*).has_infer) v.* = try fold.erase(s.ts, v.*);
                    if (s.ts.flags(v.*).has_infer) return error.OutlivesUndecided;
                }
            }
            s.table.rollback(snap);
            try s.table.owed.appendSlice(a, kept);
        }
        /// A declared term as this table compares it.
        pub fn asCompared(s: *Self, t: Term) !Term {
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
        fn owe(s: *Self, def: Def, predicate: usize, pred: Term, args: Term) !void {
            const x = try outlives.instance(s.ts, pred, args);
            if (!x.binder) {
                if (try outlives.judge(s.ts, s.q, s.env, {}, x.subject, x.bound) == .proved) return;
                if (try outlives.implied(s.ts, s.q, def, pred, false)) return;
            }
            try s.table.owed.append(s.table.a, .{ .def = def, .need = .{ .predicate = @intCast(predicate) }, .args = args });
        }
        fn evaluate(s: *Self, input: Term) anyerror!Result {
            const ts = s.ts;
            const g = try instantiate(s, input, true);
            if (ts.flags(g).has_err) return yes;
            var kind = ts.get(g);
            const args = switch (kind) {
                inline .is_trait, .is_projection => |p| p.args,
                inline .outlives_region, .outlives_ty => |p, tag| {
                    // Nobody would learn of this debt: callers record it with its declaration.
                    const subject = if (tag == .outlives_ty) p.ty else p.a;
                    const bound = if (tag == .outlives_ty) p.region else p.b;
                    return switch (try outlives.judge(ts, s.q, s.env, {}, subject, bound)) {
                        .proved => yes,
                        .open => if (ts.tag(bound) == .re_infer or ts.tag(subject) == .re_infer) yes else ambiguous,
                        .owed => error.RegionObligation,
                    };
                },
                .const_has_type => |p| return switch (ts.get(p.value)) {
                    inline .ct_int, .ct_tree => |v| if (try eq(s.table, v.ty, p.ty)) yes else no(g),
                    .ct_infer => ambiguous,
                    .ct_param => blk: {
                        for (ts.items(s.env)) |entry| {
                            const fact = ts.get(entry.term());
                            if (fact == .const_has_type and fact.const_has_type.value == p.value)
                                break :blk if (try eq(s.table, fact.const_has_type.ty, p.ty)) yes else no(g);
                        }
                        return error.ConstTypeUnavailable;
                    },
                    .ct_unevaluated => |v| blk: {
                        const declared = try fold.subst(ts, try s.q.typeOf(v.def), v.args);
                        break :blk if (try eq(s.table, declared, p.ty)) yes else no(g);
                    },
                    else => error.ConstTypeUnavailable,
                },
                else => return error.UnsupportedPredicate,
            };
            const items = ts.items(args);
            if (items.len == 0) return error.MissingSelf;
            const t = items[0].term();
            if (ts.tag(t) == .infer) {
                if (kind == .is_trait and s.q.langOf(kind.is_trait.trait) != null) {
                    if (!ts.flags(args).has_alias) if (try s.integers(kind.is_trait, items, g)) |r| return r;
                    return (try builtin.evaluate(s, g)) orelse ambiguous;
                }
                // A bound such as `T: Sized` must not choose T for the variable.
                if (ts.get(t).infer.kind == .general) return ambiguous;
            }
            if (comptime witness.known(Q)) if (s.trace) |trace| if (kind == .is_projection or kind.is_trait.polarity == .positive) {
                const tr = if (kind == .is_trait) kind.is_trait.trait else s.q.parent(kind.is_projection.def) orelse return error.MissingProjectionParent;
                const mark = trace.found.items.len;
                if (try trace.replace(s, tr, t)) |via| {
                    switch (kind) {
                        inline .is_trait, .is_projection => |*p| p.args = try witness.wrap(ts, args, t, ts.get(via).via.witness),
                        else => unreachable,
                    }
                    const r = try s.prove(try ts.make(kind));
                    if (r.status == .no) trace.found.shrinkRetainingCapacity(mark);
                    return r;
                }
            };
            if (try bounds.search(s, g, t)) |r| return r;
            if (ts.flags(args).has_alias) {
                var normalized = args;
                const answer = try s.normalize(&normalized);
                if (answer.status != .yes) return answer;
                // What is left unchanged are aliases that nothing here defines.
                if (normalized != try s.table.resolve(args)) {
                    switch (kind) {
                        inline .is_trait, .is_projection => |*p| p.args = normalized,
                        else => unreachable,
                    }
                    const answer2 = try s.prove(try ts.make(kind));
                    s.uniform = true;
                    return answer2;
                }
            }
            if (kind == .is_trait) if (try s.integers(kind.is_trait, items, g)) |r| return r;
            const tr = switch (kind) {
                .is_trait => |p| p.trait,
                .is_projection => |p| s.q.parent(p.def) orelse return error.MissingProjectionParent,
                else => unreachable,
            };
            const n = if (kind == .is_projection) (try s.q.generics(tr)).count() else items.len;
            if (n > items.len) return error.MissingTraitArguments;
            const trait_args = if (n == items.len) args else try ts.list(items[0..n]);
            if (kind == .is_projection) if (try s.rigid(g, tr, trait_args)) |answer| return answer;
            const neg = kind == .is_trait and kind.is_trait.polarity == .negative;
            const constness = if (kind == .is_trait) kind.is_trait.constness else .not;
            if (s.q.langOf(tr) == .error_union_from) {
                if (items.len != 2 or items[1].sort != .ty) return error.InvalidUnionFrom;
                const flags = ts.flags(args);
                if (flags.has_infer or flags.has_param or flags.has_placeholder) return ambiguous;
                const def = s.q.lang(.error_union) orelse return error.MissingErrorUnion;
                const path = try @import("../../ext/types/unions.zig").injection(ts, def, t, items[1].term());
                if (kind == .is_trait) return if ((path != null) != neg) yes else no(g);
                return if (try eq(s.table, kind.is_projection.term.term(), path orelse return no(g))) yes else no(g);
            }
            if (s.q.kind(tr) == .trait_alias) {
                if (neg or kind != .is_trait or constness != .not) return error.UnsupportedTraitAliasGoal;
                const answer = (try s.conditions(tr, trait_args, constness)).result;
                s.uniform = true;
                return answer;
            }
            if (comptime witness.known(Q)) if (ts.tag(t) == .via) switch (try witness.source(s.q, s.table.a, tr, ts.get(t).via.witness)) {
                .refused => return no(g),
                .fixed => {
                    if (!try witness.agreesAll(s, tr, trait_args)) return no(g);
                    const bare = try concat(ts, ts.items(try witness.strip(ts, trait_args, t)), items[n..]);
                    switch (kind) {
                        inline .is_trait, .is_projection => |*p| p.args = bare,
                        else => unreachable,
                    }
                    return s.prove(try ts.make(kind));
                },
                .witness, .receiver => {},
            };
            var chosen: ?Instance = null;
            var refused: ?Result = null;
            const r = try s.choose(tr, trait_args, neg, constness, &chosen, &refused);
            if (chosen) |inst| {
                const uniform = !s.sensitive(g) or try s.takesAny(inst.def);
                if (kind == .is_trait) {
                    s.uniform = uniform;
                    return yes;
                }
                const p = kind.is_projection;
                const imp = try s.q.impl(inst.def);
                const own = imp.provides(s.q, p.def);
                if (ts.flags(args).has_param and !imp.settles(s.q, inst.def, own)) return ambiguous;
                const from: ?Instance = if (own) |d| .{ .def = d, .args = inst.args } else s.inherited(tr, trait_args, inst.def, p.def) catch |err| return if (err == error.AmbiguousImpl) ambiguous else err;
                const subst = if (from) |i| try concat(ts, ts.items(i.args), items[n..]) else args;
                var value = try s.asCompared(try fold.subst(ts, try s.q.typeOf(if (from) |i| i.def else p.def), subst));
                // An impl's region that nothing fixes matters only where the value names it.
                if (value.isLocal() and !args.isLocal()) return ambiguous;
                var expected = p.term.term();
                // Learning the value compares nothing.
                const learns = uniform and ts.tag(s.table.shallow(expected)) == .infer;
                if (value == expected) return yes;
                const answer = try s.normalize(&value);
                if (answer.status != .yes) return answer;
                const rhs = try s.normalize(&expected);
                if (rhs.status != .yes) return rhs;
                s.uniform = learns;
                return if (try eq(s.table, value, expected)) yes else no(g);
            }
            if (r) |answer| return answer;
            if (neg) return refused orelse no(g);
            // An impl that names a type turns off an auto trait's structural
            // rule. Elsewhere a blanket impl's condition says nothing about
            // the types that the language covers itself.
            if (refused) |answer| if ((try s.q.trait(tr)).flags.auto) return answer;
            if (try builtin.evaluate(s, g)) |answer| {
                // These go part by part, and each part is a goal.
                s.uniform = kind == .is_trait and ((try s.q.trait(tr)).flags.auto or if (s.q.langOf(tr)) |l| l == .copy or l == .clone else false);
                return answer;
            }
            // Every impl and builtin rule refused the goal as it stands. What inference
            // still learns only narrows it, unless the self type itself is open.
            if (openSelf(ts, t)) return ambiguous;
            return refused orelse no(g);
        }
        /// `T: Tr` alone says nothing about `T::X`, which then equals only itself.
        /// The bound also hides every impl that could define `T::X`.
        fn rigid(s: *Self, g: Term, tr: Def, trait_args: Term) anyerror!?Result {
            const ts = s.ts;
            const p = ts.get(g).is_projection;
            const flags = ts.flags(trait_args);
            if (p.term.sort != .ty or !(flags.has_param or flags.has_alias or flags.has_placeholder)) return null;
            const bound = try bounds.search(s, try s.traitGoal(tr, trait_args), ts.items(trait_args)[0].term()) orelse return null;
            if (bound.status != .yes) return bound;
            return try s.itself(g);
        }
        /// Proves a projection whose value is only its own alias.
        pub fn itself(s: *Self, g: Term) anyerror!Result {
            const ts = s.ts;
            const p = ts.get(g).is_projection;
            const alias = try s.table.resolve(try ts.make(.{ .alias = .{ .kind = .projection, .def = p.def, .args = p.args } }));
            var expected = p.term.term();
            const answer = try s.normalize(&expected);
            if (answer.status != .yes) return answer;
            return if (try eq(s.table, alias, expected)) yes else no(g);
        }
        /// Rewrites every alias that something here defines. An alias that is
        /// left equals only itself; its own arguments are rewritten.
        pub fn normalize(s: *Self, t: *Term) anyerror!Result {
            const flags = s.ts.flags(t.*);
            if (!flags.has_alias) return yes;
            const closed = !flags.has_infer and !s.env.isLocal() and s.trace == null;
            const k = (1 << 62) | (@as(u64, @backingInt(s.env)) << 30) | @backingInt(t.*);
            const slot = &s.cache.forms[(k *% 0x9e3779b97f4a7c15) >> 54];
            if (closed) if (slot.get(k)) |hit| if (!hit.regional or s.depth != 0 or !s.table.erased) {
                s.regional = s.regional or hit.regional;
                t.* = hit.value;
                return yes;
            };
            const outside = s.regional;
            s.regional = false;
            defer s.regional = s.regional or outside;
            const reads = s.closure_reads;
            const cycles = s.cycles;
            if (@import("builtin").is_test) _ = s.cache.normalizations.fetchAdd(1, .monotonic);
            const snap = s.table.snapshot();
            var retain_bindings = false;
            defer if (retain_bindings) s.table.commit(snap) else s.table.rollback(snap);
            const obligations = &s.table.obligations;
            const mark = obligations.items.len;
            defer obligations.shrinkRetainingCapacity(mark);
            var value = t.*;
            for (0..96) |_| {
                obligations.shrinkRetainingCapacity(mark);
                value = try relate.generalize(s.table, value, obligations);
                var rewritten = false;
                // Recursive projections can relocate the shared buffer.
                for (mark..obligations.items.len) |i| {
                    const o = obligations.items[i];
                    if (s.ts.tag(o.alias) == .ct_unevaluated) {
                        const literal = try @import("constant.zig").value(s.q, o.alias, s.ts) orelse return if (s.ts.flags(o.alias).has_infer) ambiguous else error.UnevaluatedConstant;
                        try s.table.bind(o.target, literal);
                        rewritten = true;
                        continue;
                    }
                    const a = s.ts.get(o.alias).alias;
                    switch (a.kind) {
                        .free => try s.table.bind(o.target, try s.asCompared(try fold.subst(s.ts, try s.q.typeOf(a.def), a.args))),
                        .projection => {
                            const r = try s.prove(try s.ts.make(.{ .is_projection = .{ .regions = 0, .def = a.def, .args = a.args, .term = .of(.ty, o.target) } }));
                            // The rollback below ends this goal's variables; a caller may not see them.
                            if (r.status != .yes) return .{ .status = r.status, .failed = if (r.failed) |f| (if (f.isLocal()) t.* else f) else null };
                        },
                        .opaque_ => {
                            var inner = a;
                            const r = try s.normalize(&inner.args);
                            if (r.status != .yes) return r;
                            try s.table.bind(o.target, try s.ts.make(.{ .alias = inner }));
                        },
                        .inherent => return error.InherentProjection,
                    }
                    if (try s.table.resolve(o.target) != try s.table.resolve(o.alias)) rewritten = true;
                }
                value = try s.table.resolve(value);
                if (!rewritten or !s.ts.flags(value).has_alias) {
                    const independent = closed and !value.isLocal() and reads == s.closure_reads and s.table.owed.items.len == snap.owed;
                    retain_bindings = !independent;
                    if (independent and cycles == s.cycles) slot.put(if (s.regional) k | regional_bit else k, value);
                    t.* = value;
                    return yes;
                }
            }
            return overflow(t.*);
        }
        // The orphan rules close a missing impl only if an upstream
        // crate cannot add it and no downstream crate can own an input.
        pub fn disjoint(s: *Self, input: Term, owner: Def) anyerror!bool {
            const goal = s.ts.get(try s.table.resolve(input));
            if (goal != .is_trait or goal.is_trait.polarity != .positive) return false;
            const tr = goal.is_trait.trait;
            if (s.q.kind(tr) != .trait or s.q.langOf(tr) != null or (try s.q.trait(tr)).flags.auto) return false;
            const args = s.ts.items(goal.is_trait.args);
            if (args.len == 0 or args[0].sort != .ty) return error.MissingSelf;
            var local = tr.crate == owner.crate;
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
            var it = s.q.implsOf(tr, query.SelfKey.of(s.ts, args[0].term()));
            return it.next() == null;
        }
        pub fn selectImpl(s: *Self, tr: Def, args: Term) anyerror!?Instance {
            var chosen: ?Instance = null;
            var refused: ?Result = null;
            if (try s.choose(tr, args, false, .not, &chosen, &refused)) |r| switch (r.status) {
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
        fn openSelf(ts: ty.Types, t: Term) bool {
            return switch (ts.get(t)) {
                .infer => true,
                // The goal's aliases are rewritten by now, so a projection
                // without variables is one that nothing here defines.
                .alias => |x| x.kind == .opaque_ or ts.flags(t).has_infer,
                else => false,
            };
        }
        /// Commits to the only impl that can still apply to an undecided goal.
        /// Its header fixes variables now; its conditions become goals.
        pub fn expand(s: *Self, input: Term, goals: *std.ArrayList(Term)) anyerror!?Expansion {
            const ts = s.ts;
            const g = try s.table.resolve(input);
            const kind = ts.get(g);
            const tr = switch (kind) {
                .is_trait => |p| if (p.regions == 0 and p.polarity == .positive and p.constness == .not) p.trait else return null,
                .is_projection => |p| if (p.regions == 0 and p.term.sort == .ty) s.q.parent(p.def) orelse return error.MissingProjectionParent else return null,
                else => return null,
            };
            if (s.q.kind(tr) != .trait) return null;
            const all = switch (kind) {
                inline .is_trait, .is_projection => |p| p.args,
                else => unreachable,
            };
            const items = ts.items(all);
            if (ts.flags(all).has_alias) return null;
            const self = items[0].term();
            switch (ts.tag(self)) {
                .alias, .param, .placeholder, .dynamic => return null,
                .adt => {},
                // `n + x` with `x: u32` fits one impl, so a literal's `n` is that u32 and not
                // the default. The language's own impls for `uN` take `uN` alone.
                .infer => {
                    if (ts.get(self).infer.kind == .general) return null;
                    if (s.q.langOf(tr)) |lang| if (lang == .unsize or items.len < 2 or ts.flags(items[1].term()).has_infer or ts.tag(items[1].term()) == .arbitrary_int) return null;
                },
                // The language supplies impls that the index does not list.
                else => |tag| if (s.q.langOf(tr)) |lang| switch (lang) {
                    .unsize, .index, .index_mut => {},
                    .eq, .partial_ord => if (tag != .ref) return null,
                    else => return null,
                },
            }
            const flags = (try s.q.trait(tr)).flags;
            if (flags.auto or flags.specialization or flags.marker) return null;
            s.remaining = s.goal_limit;
            {
                const probe = s.table.snapshot();
                defer s.table.rollback(probe);
                if (try bounds.search(s, g, self) != null) return null;
            }
            if (s.q.langOf(tr) == .unsize) {
                const target = ts.get(items[1].term());
                if (target != .dynamic or target.dynamic.regions != 0 or target.dynamic.region != Term.re_erased) return null;
                try goals.append(s.table.a, try s.traitGoal(s.q.lang(.sized) orelse return error.MissingSized, try ts.list(&.{items[0]})));
                for (ts.items(target.dynamic.preds)) |p| try goals.append(s.table.a, try bounds.existential(s, self, p.term()));
                return .{};
            }
            const n = (try s.q.generics(tr)).count();
            const args = if (n == items.len) all else try ts.list(items[0..n]);
            var only: ?Def = null;
            var it = s.q.implsOf(tr, query.SelfKey.of(ts, self));
            var receiver = false;
            if (comptime witness.known(Q)) if (ts.tag(self) == .via) {
                const w = ts.get(self).via.witness;
                switch (try witness.source(s.q, s.table.a, tr, w)) {
                    .refused, .fixed => return null,
                    .witness => it = s.q.db.index.witnessImpls(s.q.parent(w) orelse .none, s.q.name(w)),
                    .receiver => receiver = true,
                }
            };
            if (ts.tag(self) != .via) it.want = .of(s.table, args);
            while (it.next()) |id| {
                const header = (try s.q.impl(id)).trait orelse return error.InherentInTraitIndex;
                if (header.def != tr) continue;
                it.learn(.of(s.table, header.args));
                const probe = s.table.snapshot();
                defer s.table.rollback(probe);
                switch ((try s.apply(id, args, .not)).result.status) {
                    .no => continue,
                    .overflow => return null,
                    .yes, .ambiguous => {},
                }
                if (only != null or header.polarity != .positive) return null;
                only = id;
            }
            const id = only orelse return null;
            const imp = try s.q.impl(id);
            if (kind == .is_projection and !imp.settles(s.q, id, imp.provides(s.q, kind.is_projection.def))) return null;
            if (comptime witness.known(Q)) if (receiver and witness.direct(s.q, id, imp) and !try witness.agrees(s, id, tr, args)) return null;
            const head = try s.instance(id, args);
            if (head.result.status != .yes) return null;
            const vars = head.args;
            try s.oweHeader(id, imp.trait.?.args, vars);
            // The caller compares a projection's value.
            if (kind == .is_projection or !try s.takesAny(id)) if (s.sensitive(g)) try s.oweGoal(g, true);
            for (try s.q.predicates(id), 0..) |p, i| {
                if (outlives.is(ts, p)) {
                    try s.owe(id, i, p, vars);
                    continue;
                }
                var k = ts.get(try fold.subst(ts, p, vars));
                if (k == .is_trait and k.is_trait.constness == .maybe) k.is_trait.constness = .not;
                try goals.append(s.table.a, try ts.make(k));
            }
            if (kind == .is_trait) return .{};
            const p = kind.is_projection;
            const item = imp.provides(s.q, p.def);
            const subst = if (item != null) try concat(ts, ts.items(vars), items[n..]) else all;
            return .{ .value = try fold.subst(ts, try s.q.typeOf(item orelse p.def), subst), .expected = p.term.term() };
        }
        /// The item that `child` leaves out and the impl it specializes has,
        /// with that impl's arguments. It comes before the trait's default.
        pub fn inherited(s: *Self, tr: Def, args: Term, child: Def, item: Def) anyerror!?Instance {
            if ((try s.q.impl(child)).has_defaults) return null;
            const key = query.SelfKey.of(s.ts, s.ts.items(args)[0].term());
            var it = s.q.implsOf(tr, key);
            var found: ?Instance = null;
            var parent: ?Def = null;
            while (it.next()) |id| {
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
                if (found != null) return error.AmbiguousImpl;
                found = .{ .def = member, .args = a.args };
                parent = id;
            }
            // The variables of the search are gone.
            if (found) |*f| if (f.args.isLocal()) {
                f.args = (try s.apply(parent.?, args, .not)).args;
            };
            return found;
        }
        fn choose(s: *Self, tr: Def, args: Term, neg: bool, constness: ty.Constness, out: *?Instance, refused: *?Result) anyerror!?Result {
            const self = s.ts.items(args)[0].term();
            var named: ?Def = null;
            if (comptime witness.known(Q)) if (s.ts.tag(self) == .via) {
                const w = s.ts.get(self).via.witness;
                switch (try witness.source(s.q, s.table.a, tr, w)) {
                    .refused => return no(try s.traitGoal(tr, args)),
                    .fixed => {
                        if (!try witness.agreesAll(s, tr, args)) return no(try s.traitGoal(tr, args));
                        return s.choose(tr, try witness.strip(s.ts, args, self), neg, constness, out, refused);
                    },
                    .witness => named = w,
                    .receiver => {},
                }
            };
            // A rigid parameter can match only blanket impls. Inference
            // variables still need the unrestricted iterator.
            var it = if (comptime @hasField(@TypeOf(s.q.*), "db")) switch (s.ts.tag(self)) {
                .param, .placeholder => s.q.db.index.blanketImpls(tr),
                .via => switch (s.ts.tag(s.ts.get(self).via.ty)) {
                    // What T gets from a bound may be a blanket impl.
                    .param, .placeholder => s.q.db.index.blanketImpls(tr),
                    else => s.q.implsOf(tr, query.SelfKey.of(s.ts, self)),
                },
                else => s.q.implsOf(tr, query.SelfKey.of(s.ts, self)),
            } else s.q.implsOf(tr, query.SelfKey.of(s.ts, self));
            if (comptime witness.known(Q)) if (named) |w| {
                it = s.q.db.index.witnessImpls(s.q.parent(w) orelse .none, s.q.name(w));
            };
            // Shapes are of headers as written, for T and not for `T via W`.
            if (s.ts.tag(self) != .via) it.want = .of(s.table, args);
            var best: ?Instance = null;
            var indebted = false;
            var uncertain = false;
            const reads = s.closure_reads;
            while (it.next()) |id| {
                const imp = try s.q.impl(id);
                const header = imp.trait orelse return error.InherentInTraitIndex;
                if (header.def != tr) continue;
                if (constness != .not and header.constness != .const_) continue;
                it.learn(.of(s.table, header.args));
                const probe = s.table.snapshot();
                defer s.table.rollback(probe);
                const regional = s.regional;
                const a = try s.apply(id, args, constness);
                switch (a.result.status) {
                    .no => {
                        // It fails whatever the lifetimes are.
                        s.regional = regional;
                        if (a.result.failed != null) refused.* = a.result;
                        continue;
                    },
                    .overflow => return a.result,
                    .ambiguous => {
                        // `impl<T> !Iterator for [T]` proves nothing about `[?T]: Iterator`, however
                        // T turns out. For an auto trait it may turn off the structural rule.
                        if ((header.polarity == .negative) == neg or (try s.q.trait(tr)).flags.auto) uncertain = true;
                        continue;
                    },
                    .yes => {},
                }
                if (comptime witness.known(Q)) if (s.ts.tag(self) == .via and named == null and witness.direct(s.q, id, imp)) {
                    if (!try witness.agrees(s, id, tr, args)) continue;
                };
                if ((header.polarity == .negative) != neg) return if (args.isLocal()) ambiguous else no(try s.traitGoal(tr, args));
                if (best) |old| {
                    const prev = try s.q.impl(old.def);
                    if (args.isLocal()) return ambiguous;
                    if (prev.has_defaults == imp.has_defaults) {
                        if (!(try s.q.trait(tr)).flags.marker) return ambiguous;
                        continue;
                    }
                    if (imp.has_defaults) continue;
                }
                best = .{ .def = id, .args = a.args };
                indebted = s.table.owed.items.len != probe.owed;
            }
            if (uncertain) return ambiguous;
            var inst = best orelse return null;
            // Every trial was undone, and with it what one taught about a closure's signature.
            if (indebted or reads != s.closure_reads or args.isLocal() or inst.args.isLocal() or s.env.isLocal()) {
                const a = try s.apply(inst.def, args, constness);
                if (a.result.status != .yes) return a.result;
                inst.args = a.args;
            }
            out.* = inst;
            return yes;
        }
        fn apply(s: *Self, id: Def, args: Term, constness: ty.Constness) anyerror!Attempt {
            const head = try s.instance(id, args);
            if (head.result.status != .yes) return head;
            const out = try s.conditions(id, head.args, constness);
            if (out.result.status == .yes) try s.oweHeader(id, (try s.q.impl(id)).trait.?.args, out.args);
            return out;
        }
        /// The impl's arguments once its header matches.
        fn instance(s: *Self, id: Def, args: Term) anyerror!Attempt {
            const refuted: Attempt = .{ .result = .{ .status = .no } };
            const imp = try s.q.impl(id);
            var pattern = imp.trait.?.args;
            if (comptime witness.known(Q)) {
                const self = s.ts.items(args)[0].term();
                if (s.ts.tag(self) == .via and witness.direct(s.q, id, imp)) pattern = try witness.wrap(s.ts, pattern, imp.self, s.ts.get(self).via.witness);
            }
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
            if (answer == .unsure) {
                const header = try s.asCompared(try fold.subst(s.ts, pattern, vars));
                // `impl<I> Of<<Bi<I> as St>::Ck> for Bi<I>`: the other arguments say what
                // I is, and only then has the alias a value.
                const obligations = &s.table.obligations;
                const mark = obligations.items.len;
                defer obligations.shrinkRetainingCapacity(mark);
                if (!try eq(s.table, try relate.generalize(s.table, header, obligations), args)) return refuted;
                // Normalizing can relocate the shared buffer.
                for (mark..obligations.items.len) |i| {
                    const o = obligations.items[i];
                    var value = try s.table.resolve(o.alias);
                    const reduced = try s.normalize(&value);
                    if (reduced.status != .yes) return .{ .result = reduced };
                    if (!try eq(s.table, o.target, value)) return refuted;
                }
            }
            return .{ .result = yes, .args = vars };
        }
        fn conditions(s: *Self, id: Def, vars: Term, constness: ty.Constness) anyerror!Attempt {
            const predicates = try s.q.predicates(id);
            // A later projection can constrain an earlier obligation. Revisit
            // only stalled predicates while the set of answers grows.
            var inline_goals: [16]Term = undefined;
            const pending = if (predicates.len <= inline_goals.len) inline_goals[0..predicates.len] else try s.table.a.alloc(Term, predicates.len);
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
                    var goal = try s.asCompared(try fold.subst(s.ts, p, try s.table.resolve(vars)));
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
            if (owes) for (predicates, 0..) |p, i| if (outlives.is(s.ts, p)) try s.owe(id, i, p, args);
            // `T: 'a` alone never binds 'a. Left free, it would make a settled impl look undecided.
            return .{ .result = yes, .args = try s.asCompared(args) };
        }
    };
}
test {
    _ = integer;
    _ = @import("world.zig");
}

test "rust.types.solve trait aliases require every bound and associated equality" {
    const t = @import("std").testing;
    const check = @import("../../tests/solve.zig").check;
    const defs = " #[lang=\"sized\"] trait S {} trait A {type X;} trait B {} trait Both=A<X=u8>+B; fn need<T:Both>(_:T){} struct V; impl A for V{type X=u8;}";
    try t.expect(try check("fn f(){need(V)}" ++ defs ++ " impl B for V{}") == null);
    try t.expect(try check("fn f(){need(V)}" ++ defs) == .unsatisfied_bound);
    try t.expect(try check("fn f(){need(W)}" ++ defs ++ " struct W; impl B for W{} impl A for W{type X=u16;}") == .unsatisfied_bound);
}
test "rust.types.solve a type around an associated type without a value decides" {
    const t = std.testing;
    const check = @import("../../tests/solve.zig").check;
    const defs = " #[lang=\"sized\"] trait S{} trait A{type X;} trait B{} impl B for &u8{} trait C{} impl<T> C for &T{} fn need<T:C>(_:T){} fn exact<T:B>(_:T){}";
    try t.expect(try check("fn f<T:A>(x:&T::X){need(x)}" ++ defs) == null);
    try t.expect(try check("fn f<T:A>(x:&T::X){exact(x)}" ++ defs) == .unsatisfied_bound);
    try t.expect(try check("fn f<T:A<X=u8>>(x:&T::X){exact(x)}" ++ defs) == null);
}
test "rust.types.solve const trait calls require a const implementation or conditional bound" {
    const t = std.testing;
    const check = @import("../../tests/solve.zig").check;
    const defs = " #[lang=\"sized\"] trait S{} const trait A{fn n(&self)->u8;} struct V;";
    try t.expect(try check("const fn f(v:&V)->u8{v.n()}" ++ defs ++ " impl const A for V{fn n(&self)->u8{1}}") == null);
    try t.expect(try check("const fn f(v:&V)->u8{v.n()}" ++ defs ++ " impl A for V{fn n(&self)->u8{1}}") == .not_const);
    try t.expect(try check("const fn f<T:[const] A>(v:&T)->u8{v.n()}" ++ defs) == null);
    try t.expect(try check("const fn f<T:A>(v:&T)->u8{v.n()}" ++ defs) == .not_const);
}

test "rust.types.solve a const callable bound asks the signature of the function item" {
    const t = std.testing;
    const check = @import("../../tests/solve.zig").check;
    const defs = "#[lang=\"sized\"] trait S{} #[lang=\"tuple_trait\"] trait Tu{} #[lang=\"fn_once\"] const trait O<A:Tu>{#[lang=\"fn_once_output\"] type Output;} " ++
        "const trait A{fn n(self)->u8;} struct V; struct N(u8); struct P; impl const A for V{fn n(self)->u8{1}} impl A for P{fn n(self)->u8{1}}" ++
        "const fn need<X:Tu,F:const O<X,Output=R>,R>(_:X,_:F){} const fn c(x:u8)->bool{true} fn r(x:u8)->bool{true} const fn cond<T:[const] A>(x:T)->u8{0} ";
    const cases = [_]struct { []const u8, ?@import("../../body/typed.zig").Code }{
        .{ "need((0u8,),c)", null },
        .{ "need((0u8,),r)", .unsatisfied_bound },
        .{ "need((true,),c)", .unsatisfied_bound },
        .{ "need((0u8,),N)", null },
        .{ "need((0u8,),c as fn(u8)->bool)", .unsatisfied_bound },
        .{ "need((V,),V::n)", null },
        .{ "need((P,),P::n)", .unsatisfied_bound },
        .{ "need((V,),cond::<V>)", null },
        .{ "need((P,),cond::<P>)", .unsatisfied_bound },
    };
    inline for (cases) |case| {
        errdefer std.debug.print("{s}\n", .{case[0]});
        try t.expectEqual(case[1], try check("fn f(){" ++ case[0] ++ "} " ++ defs));
    }
}

test "rust.types.solve compare associated types on both sides of a bound" {
    const t = std.testing;
    const check = @import("../../tests/solve.zig").check;
    const defs = "fn f(){need(V)} #[lang=\"sized\"] trait S{} trait A{type X;} struct V; struct W; impl A for V{type X=u8;} fn need<T:A<X=<W as A>::X>>(_:T){}";
    try t.expect(try check(defs ++ " impl A for W{type X=u8;}") == null);
    try t.expect(try check(defs ++ " impl A for W{type X=u16;}") == .projection_mismatch);
}

test "rust.types.solve settle what only a where clause, a closure or a computed length decides" {
    const t = std.testing;
    const check = @import("../../tests/solve.zig").check;
    const defs = "#[lang=\"sized\"] trait S{} #[lang=\"tuple_trait\"] trait Tu{} #[lang=\"fn_once\"] trait O<A:Tu>{#[lang=\"fn_once_output\"] type Output;} " ++
        "trait It{type X; fn map<G:O<(Self::X,)>>(self,g:G);} struct C<I>(I); struct R<'a>(&'a u8); impl<'a> It for R<'a>{type X=&'a u8;} impl<'a,I:It<X=&'a T>,T:'a> It for C<I>{type X=T;} " ++
        "trait P<'a>{type Z; } trait Rev<'a>{} struct Zs<'a>(&'a u8); impl<'a> Rev<'a> for Zs<'a>{} impl<'a> P<'a> for u8{type Z=Zs<'a>;} impl<'a> P<'a> for u16{type Z=Zs<'static>;} fn rev<T>(_:T) where for<'a> T:P<'a,Z:Rev<'a>>{} " ++
        "trait Pat{} impl Pat for u8{} impl<F:O<(u8,),Output=bool>> Pat for F{} fn find<T:Pat>(_:T){} fn eat(_:u8)->bool{true} " ++
        "trait D{fn d()->Self;} trait Never{} impl<T:Never> D for T{fn d()->T{loop{}}} impl D for [u8;4-1]{fn d()->[u8;4-1]{loop{}}} impl D for [u8;4-2]{fn d()->[u8;4-2]{loop{}}} " ++
        "struct Two{a:u8,b:bool} impl D for Two{fn d()->Two{loop{}}} unsafe fn risky()->u8{1} ";
    const cases = [_]struct { []const u8, ?@import("../../body/typed.zig").Code }{
        .{ "C(R(&1)).map(|x|{let y:u8=x;})", null },
        .{ "C(R(&1)).map(|x|{let y:bool=x;})", .mismatched_types },
        .{ "rev(1u8)", null },
        .{ "find(|c| eat(c))", null },
        .{ "find(|c|{let x:u8=c; true})", null },
        .{ "find(|c|{1u8})", .unsatisfied_bound },
        .{ "let x:[u8;3]=D::d();", null },
        .{ "let x:[u8;4]=D::d();", .unsatisfied_bound },
        .{ "let x=Two{a:1,..D::d()};", null },
        .{ "let x=Two{a:1,..true};", .mismatched_types },
        .{ "unsafe{const{risky()};}", .not_const },
        .{ "const{risky()};", .needs_unsafe },
        .{ "const{|x:u8|eat(x)};", null },
    };
    inline for (cases) |case| {
        errdefer std.debug.print("{s}\n", .{case[0]});
        try t.expectEqual(case[1], try check("fn f(){" ++ case[0] ++ "} " ++ defs));
    }
}

test "rust.types.solve each part of a goal waits for what the other parts decide" {
    const check = @import("../../tests/solve.zig").check;
    const defs = " #[lang=\"sized\"] trait S{} #[lang=\"tuple_trait\"] trait Tu{} #[lang=\"copy\"] trait Cy{} #[lang=\"drop\"] trait Dr{fn drop(&mut self);} " ++
        "#[lang=\"fn_once\"] #[rustc_paren_sugar] trait O<A:Tu>{#[lang=\"fn_once_output\"] type Output;} #[lang=\"fn_mut\"] #[rustc_paren_sugar] trait M<A:Tu>:O<A>{} " ++
        "trait P{type X;type E;} struct Bi<I>(I); struct Cp<T>(T); impl<I> P for Bi<I>{type X=Cp<I>;type E=u8;} trait Of<T>{} impl<I> Of<<Bi<I> as P>::X> for Bi<I>{} fn of<A:Of<B>,B>(){} fn same<A:P,B:P<E=A::E>>(){} " ++
        "trait N{fn last(self)->u8 where Self:S;} impl<T> !N for [T]{} struct V<T>(T); impl<T> [T]{fn last(&self)->&T{loop{}}} impl<T> V<T>{fn new()->V<T>{loop{}} fn put(&self,t:T){} fn all(&self)->&[T]{loop{}}} " ++
        "#[lang=\"add\"] trait A<R>{type Out;fn add(self,r:R)->Self::Out;} impl A<u8> for u8{type Out=u8;fn add(self,r:u8)->u8{r}} impl A<u32> for u32{type Out=u32;fn add(self,r:u32)->u32{r}} impl<'a> A<&'a str> for V<u8>{type Out=u8;fn add(self,r:&'a str)->u8{1}} " ++
        "fn id<T>(t:T)->T{t} fn call<F:M(u8)->u8>(f:F){} enum K{L{a:V<u8>,b:u8},R(u8)} struct G<T:?S>(*const T); type Ga<T>=G<T>; impl<T:?S> G<T>{fn mk(){}} struct L<const Z:usize>(u8); const Z:usize=3; " ++
        "#[lang=\"unsize\"] trait Un<T:?S>{} #[lang=\"coerce_unsized\"] trait Co<T>{} fn stat(x:&'static u8)->u8{1} fn take<X:O<(&'static u8,),Output=u8>>(x:X){} ";
    const Code = @import("../../body/typed.zig").Code;
    inline for ([_]struct { []const u8, ?Code }{
        .{ "fn f<T>(){of::<Bi<T>,Cp<T>>()}", null },
        .{ "fn f<T>(){of::<Bi<T>,Cp<u8>>()}", .unsatisfied_bound },
        .{ "fn f<E,A:P<E=E>,B:P<E=E>>(){same::<A,B>()}", null },
        .{ "fn f<E,X,A:P<E=E>,B:P<E=X>>(){same::<A,B>()}", .projection_mismatch },
        .{ "fn f(){let v=V::new(); v.all().last(); v.put(1u8)}", null },
        .{ "fn f(n:u32)->u32{let x=id(1); id(x)+n}", null },
        .{ "fn f(n:u32)->u32{let x=1; let y:&u8=&x; x+n}", .mismatched_types },
        .{ "fn f(v:V<u8>,s:&&str)->u8{v+s}", null },
        .{ "fn f(v:V<u8>,s:&u8)->u8{v+s}", .mismatched_types },
        .{ "fn f(k:K){call(|n|match k{K::L{b,..}=>b,K::R(b)=>b})}", null },
        .{ "fn f(k:K){call(|n|{if let K::L{b,..}=k{b}else{n}})}", null },
        .{ "fn f(k:K){call(|n|match k{K::L{a,b}=>b,K::R(b)=>b})}", .unsatisfied_bound },
        .{ "fn f(k:K){call(|n|match {k}{K::L{b,..}=>b,K::R(b)=>b})}", .unsatisfied_bound },
        .{ "fn f<T:?S>(){Ga::<T>::mk()}", null },
        .{ "fn f(x:&'static L<Z>)->&'static L<3>{x}", null },
        .{ "fn f(x:&'static L<Z>)->&'static L<4>{x}", .unsatisfied_bound },
        .{ "fn f(){take(stat)}", null },
    }) |case| {
        errdefer std.debug.print("{s}\n", .{case[0]});
        try std.testing.expectEqual(case[1], try check(case[0] ++ defs));
    }
}
