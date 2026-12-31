//! Every lifetime constraint of one body, in one place. Bodies erase their
//! regions; here each region position of each type gets a node again, and the
//! declared signatures, fields, impl headers and bounds relate the nodes. An
//! edge `a -> b` says that a outlives b, so whatever a may be, b may be too.
//!
//! Two nodes are special. `static` outlives all. `unknown` stands for a
//! constraint that this file cannot express: a loan that reaches it holds to the
//! end of the body, and a conflict that this causes leaves the body undecided.
//!
//! A closure type gets one extra region argument for each region of its captures and its
//! signature, and a last one that joins all. What the body of a closure needs between those is
//! owed where the closure is made. A coroutine is a closure here, and its signature is what it
//! returns and yields.
const std = @import("std");
const IdMap = @import("../../map.zig").Map;
const g = @import("../graph.zig");
const Code = @import("../fault.zig").Code;
const ids = @import("../../ids.zig");
const ty = @import("../../types/ty.zig");
const fold = @import("../../types/fold.zig");
const infer = @import("../../types/infer.zig");
const solve = @import("../../types/solve/root.zig");
const evidence = @import("../../types/solve/bounds.zig");
const outlives = @import("../../types/outlives.zig");
const query = @import("../../types/query.zig");
const variance = @import("../../types/variance.zig");
const Way = variance.Way;
const Def = ids.Def;
const T = ty.Term;
const Arg = ty.Arg;
const A = std.mem.Allocator;
const ArrayList = std.ArrayList;
const AutoHashMapUnmanaged = std.AutoHashMapUnmanaged;
const meta = std.meta;
const assert = std.debug.assert;

pub const Node = u32;
pub const static: Node = 0;
pub const unknown: Node = 1;
/// `guess`: stricter than the language, so a failure through it proves nothing.
pub const Edge = struct { from: Node, to: Node, guess: bool = false, at: @FieldType(g.BlockInfo, "origin") };
/// A node with an identity of its own. A placeholder stands for every
/// lifetime at once, so nothing made before it can depend on it.
/// A projection also outlives what everything with an edge into `args` outlives.
/// `subject`: the generic type that the node stands for.
/// `fault`: what a failure through it is. Null for a placeholder of which some promise may be unknown.
pub const Rigid = struct {
    node: Node,
    placeholder: bool = false,
    fault: ?Code = .lifetime,
    args: ?Node = null,
    subject: ?T = null,
};
/// The records of `typed.Outlives` whose edges exist.
pub const Debt = struct { def: Def, need: outlives.Need, args: T };
pub const Paid = std.HashMapUnmanaged(Debt, void, struct {
    /// `Map` cannot hash a union, and the general hash reads it field by field.
    pub fn hash(_: @This(), d: Debt) u64 {
        const payload: u32 = switch (d.need) {
            .predicate => |i| i,
            .goal => |t| @backingInt(t),
            .header, .result => 0,
        };
        const Key = struct { def: Def, args: T, payload: u32, tag: u32 };
        const key: Key = .{
            .def = d.def,
            .args = d.args,
            .payload = payload,
            .tag = @backingInt(meta.activeTag(d.need)),
        };
        return (@import("../../map.zig").Context(Key){}).hash(key);
    }

    pub fn eql(_: @This(), x: Debt, y: Debt) bool {
        return meta.eql(x, y);
    }
}, std.hash_map.default_max_load_percentage);

/// A lifetime that a closure body and the body around it both know: `'static`,
/// a rigid node of their common bounds, a hidden region of the closure's type, or a generic type,
/// in which each region variable is the `code` of an end.
pub const End = union(enum) {
    static,
    shared: u32,
    hidden: u32,
    subject: T,

    pub fn code(e: End) ?u32 {
        return switch (e) {
            .shared => |i| 2 * i,
            .hidden => |i| 2 * i + 1,
            .static, .subject => null,
        };
    }

    fn decode(n: u32) End {
        return if (n % 2 == 0) .{ .shared = n / 2 } else .{ .hidden = n / 2 };
    }
};
/// `from` must outlive `to` for the body of a closure to be right.
/// `guess` as for an `Edge`.
pub const Need = struct { from: End, to: End, guess: bool };
/// Of each closure in a family, whose bodies are checked before the one around them.
pub const Needs = IdMap(Def, []const Need);

const Row = struct { pred: T, def: Def, erased: T };
/// `awaited`: of an async closure, what the future that it returns gives.
const Sig = struct { inputs: []const Arg, output: T, awaited: ?T = null };
const Part = struct { t: T, variant: u32, index: u32 };
const Demand = struct { def: Def, args: T, thorough: u32 };
/// `thorough` asks more of the same goal.
const Goal = struct { pred: T, thorough: u32 };
/// A suspended local auto-trait goal, keyed by `(proved, thorough)` so recursive ADTs and repeated locals settle once.
const HeldMode = packed struct(u32) { proved: bool, thorough: bool, _: u30 = 0 };
const HeldGoal = struct { pred: T, mode: u32 };
const Position = struct { node: Node, way: Way };
/// What names one function in a call: its type without lifetimes, and what else decides the constraints of naming it.
/// Everything that only the body decides, such as its bounds, is the same for all calls in it.
const Callee = struct { t: T, hidden: u32, how: u32 };
const Span = struct { start: usize, len: usize };
/// The constraints of one call's function, as places in the lists. Nodes from `base` on are its own: the same
/// constraints with others in their place are those of the next call.
const Record = struct { base: Node, nodes: Node, rigid: Span, hard: Span, returned: Span, sig: ty.List };
/// Each replay is compared with the walk that it saves. In all tests, and in a program that asks for it.
const compares = @import("builtin").is_test or @hasDecl(@import("root"), "compare_replays");
/// A region of the value behind an opaque type. It has to be one of the lifetimes that
/// the type captures, or `'static`: the caller sees no others.
pub const Choice = struct { node: Node, from: []const Node };
const max_depth = ty.nesting_limit;

pub fn Constraints(comptime Q: type) type {
    return struct {
        const S = @This();
        const Solver = solve.Solver(Q);
        a: A,
        ts: ty.Types,
        q: Q,
        cache: *solve.Cache,
        b: *const g.Body,
        /// The arguments that the owner is instantiated with.
        args: ty.List,
        paid: ?*Paid,
        thorough: bool,
        /// Only outlives bounds are asked. See `allows`.
        outlives_only: bool = false,
        /// The body is this coroutine: it runs on the tuple of the captures, and then what resumes it.
        coroutine: ?T,
        /// Some type here is `Copy` for some lifetimes only: see `Facts.guarded`.
        guarded: bool,
        /// Null: no other body can take on what a closure needs.
        needs: ?*Needs,
        /// How many rigid nodes the common bounds made.
        shared: usize = 0,
        /// The rigid nodes of a closure's own hidden regions.
        own_hidden: struct { start: usize = 0, len: usize = 0 } = .{},
        captures: IdMap(T, T) = .empty,
        counts: IdMap(struct { def: Def, coroutine: bool }, usize) = .empty,
        table: infer.Table,
        nodes: Node = 0,
        rigid: ArrayList(Rigid) = .empty,
        yielded: T = .unit,
        hard: ArrayList(Edge) = .empty,
        /// From the result. A loan that only these let out is one that the body returns.
        returned: ArrayList(Edge) = .empty,
        out: enum { hard, returned } = .hard,
        /// What the signature and its bounds promise about rigid nodes.
        known: ArrayList(Edge) = .empty,
        choices: ArrayList(Choice) = .empty,
        /// Which functions `partial` says yes for.
        partials: IdMap(Def, bool) = .empty,
        /// The value behind each opaque type that the body defines.
        hidden_types: IdMap(Def, T) = .empty,
        locals: []T = &.{},
        /// The region that each borrow statement creates.
        borrows: []?Node = &.{},
        /// Whose generics the body names: not a closure or a block in it.
        item: Def = undefined,
        generic: ty.List = .no_args,
        /// The late-bound lifetimes of the item: a closure in it can name them too.
        late: ty.List = .no_args,
        /// The bounds of the body's owner and everything they imply.
        env: []const Row = &.{},
        erased_env: T = .no_args,
        subjects: IdMap(T, Node) = .empty,
        /// The projections with a promise, as the promises wrote them, by their erased type.
        promised: IdMap(T, ArrayList(T)) = .empty,
        due: ArrayList(Due) = .empty,
        landed: IdMap(T, void) = .empty,
        /// Signatures of closed function pointers, opened for any lifetimes.
        openings: IdMap(T, T) = .empty,
        quiets: IdMap(T, bool) = .empty,
        erasures: IdMap(T, T) = .empty,
        projections: IdMap(T, T) = .empty,
        /// Those whose value is being looked for, without lifetimes.
        sought: IdMap(T, void) = .empty,
        /// How often one of those stood for itself. What was made meanwhile is no answer to keep.
        interim: usize = 0,
        fields: IdMap(Part, T) = .empty,
        sources: IdMap(T, []const Row) = .empty,
        meanings: IdMap(T, T) = .empty,
        lasting: IdMap(T, []const T) = .empty,
        goals: IdMap(Goal, void) = .empty,
        held_autos: IdMap(HeldGoal, void) = .empty,
        /// What `demand` has proved. A call names its function twice: as an operand, and for its signature.
        demanded: IdMap(Demand, void) = .empty,
        /// See `general`.
        generals: IdMap(struct { trait: Def, args: T }, bool) = .empty,
        /// Null after one call that made nodes which stand for any lifetime. A goal without lifetimes of the body
        /// makes those once for all calls, so the next call says which are its own.
        records: IdMap(Callee, ?Record) = .empty,
        sealed: bool = false,
        autos: [2]IdMap(T, bool) = @splat(.empty),
        /// Structs whose fields `implied` has read.
        budget: u32 = 1 << 16,
        /// Some promise is missing. A failure is then no proof that the body is wrong.
        vague: bool = false,
        living: bool = false,
        guess: bool = false,
        at: @FieldType(g.BlockInfo, "origin"),

        // Nodes and edges.

        /// How many nodes there are, for tables with a row each. There can be no more after this.
        pub fn seal(s: *S) u32 {
            s.sealed = true;
            return s.nodes;
        }

        fn node(s: *S) !Node {
            assert(!s.sealed);
            if (s.nodes == 1 << 22) return error.GapRegionCount;
            defer s.nodes += 1;
            return s.nodes;
        }

        fn term(s: *S, n: Node) !T {
            // Keep 'static identical in a written bound and in the same
            // bound implied by a supertrait after resolving a projection.
            if (n == static) return .re_static;
            return s.ts.make(.{ .re_infer = .{ .id = n } });
        }

        fn fresh(s: *S) !T {
            return s.term(try s.node());
        }

        fn universal(s: *S) !Node {
            const n = try s.node();
            try s.rigid.append(s.a, .{ .node = n });
            return n;
        }

        /// `.lifetime` for a signature that is written out, promises included.
        fn placeholder(s: *S, fault: ?Code) !Node {
            const n = try s.node();
            try s.rigid.append(s.a, .{ .node = n, .placeholder = true, .fault = fault });
            return n;
        }

        fn edge(s: *S, from: Node, to: Node) !void {
            if (from == to) return;
            try (switch (s.out) {
                .hard => &s.hard,
                .returned => &s.returned,
            }).append(s.a, .{ .from = from, .to = to, .at = s.at, .guess = s.guess });
        }

        fn both(s: *S, a: Node, b: Node) !void {
            try s.edge(a, b);
            try s.edge(b, a);
        }

        /// Null: bound below a type that both sides share.
        fn id(s: *S, region: T) ?Node {
            return switch (s.ts.get(region)) {
                .re_infer => |v| v.id,
                .re_static => static,
                .re_bound => null,
                else => unknown,
            };
        }

        /// The node of a region outside every binder.
        fn free(s: *S, region: T) !Node {
            return s.id(region) orelse error.GapBoundRegion;
        }

        // Terms.

        /// No region, hidden region or projection below: nothing to relate.
        pub fn quiet(s: *S, t: T) anyerror!bool {
            if (@backingInt(t) < @backingInt(T.re_static)) return true;
            if (s.ts.flags(t).has_infer or s.ts.flags(t).has_region) return false;
            if (s.quiets.get(t)) |known| return known;
            var w: Loud = .{ .s = s };
            _ = try fold.mapChildren(s.ts, t, &w);
            const answer = !w.found and switch (s.ts.tag(t)) {
                .re_erased, .closure, .coroutine, .coroutine_closure, .alias => false,
                else => true,
            };
            try s.quiets.put(s.a, t, answer);
            return answer;
        }

        const Loud = struct {
            s: *S,
            found: bool = false,

            pub fn visit(w: *Loud, t: T) anyerror!T {
                w.found = w.found or !try w.s.quiet(t);
                return t;
            }
        };

        fn hides(k: ty.Kind) bool {
            return switch (k) {
                .closure, .coroutine, .coroutine_closure => true,
                // The arguments of an opaque type name every lifetime that it captures.
                else => false,
            };
        }

        fn hidden(s: *S, k: ty.Kind) !?[]const Arg {
            if (!hides(k)) return null;
            const def, const args = switch (k) {
                inline .closure, .coroutine, .coroutine_closure, .alias => |v| .{ v.def, s.ts.items(v.args) },
                else => unreachable,
            };
            const count = try query.arity(s.q, s.ts, def);
            return if (args.len == count) null else args[count..];
        }

        fn hiddenCount(s: *S, k: ty.Kind) !usize {
            const it = try madeOf(k);
            if (s.counts.get(.{ .def = it.def, .coroutine = it.coroutine })) |n| return n;
            var w: Fill = .{ .s = s, .given = null };
            _ = try s.filled(&w, it);
            try s.counts.put(s.a, .{ .def = it.def, .coroutine = it.coroutine }, w.next + 1);
            return w.next + 1;
        }

        const Made = struct { def: Def, args: ty.List, coroutine: bool };

        fn madeOf(k: ty.Kind) !Made {
            return switch (k) {
                inline .closure, .coroutine_closure => |v| .{ .def = v.def, .args = v.args, .coroutine = false },
                .coroutine => |v| .{ .def = v.def, .args = v.args, .coroutine = true },
                else => error.GapClosureInfo,
            };
        }

        const Parts = struct { captures: T, tys: []const Arg };

        /// What a closure holds and its signature. Each unnamed lifetime in them is
        /// a hidden region of its own, except in the inputs of a signature whose
        /// binder nothing names: those serve any lifetime.
        fn filled(s: *S, w: *Fill, def: Made) !Parts {
            if (def.coroutine) {
                const info = try s.q.coroutine(def.def);
                const captures = try w.visit(info.captures);
                const tys = try s.a.dupe(
                    Arg,
                    &.{ .of(.ty, try w.visit(info.output)), .of(.ty, try w.visit(info.yield_ty)) },
                );
                return .{ .captures = captures, .tys = tys };
            }
            const c = try s.q.callable(def.def);
            const captures = try w.visit(c.captures);
            const named = c.signature.bound != T.no_args;
            const tys = try s.a.dupe(
                Arg,
                s.ts.items(if (named) c.signature.bound else s.ts.get(c.signature.sig).sig.tys),
            );
            // The future is another at each call, and its type is made there. What it gives is the same.
            if (!named and
                s.ts.tag(tys[tys.len - 1].term()) == .coroutine and
                s.ts.get(tys[tys.len - 1].term()).coroutine.def == def.def)
                tys[tys.len - 1] = .of(.ty, (try s.q.coroutine(def.def)).output);
            for (tys, 1..) |*arg, i| {
                if (named or i == tys.len or c.signature.regions == 0) {
                    arg.* = .of(.ty, try w.visit(arg.term()));
                }
            }
            return .{ .captures = captures, .tys = tys };
        }

        /// The inputs of a closure and its result, for one opening of its binder: of an async closure, what
        /// its future gives. For a coroutine, what it returns and what it yields.
        fn signed(s: *S, t: T, late: T) !T {
            const k = s.ts.get(t);
            var w: Fill = .{ .s = s, .given = try s.hidden(k) orelse return error.GapClosureInfo };
            const it = try madeOf(k);
            return fold.open(s.ts, try fold.subst(s.ts, try s.ts.list((try s.filled(&w, it)).tys), it.args), late);
        }

        /// The same, for one use of the closure in the body around it.
        fn used(s: *S, t: T) !T {
            const late = try s.boundRegions(
                (try s.q.callable((try madeOf(s.ts.get(t))).def)).signature.regions,
                .fresh,
            );
            return s.land(try s.signed(t, try s.ts.list(late)), .fresh);
        }

        /// One call of an async closure. With `every`,
        /// the call is right for any lifetimes that the caller could choose.
        fn future(s: *S, t: T, lent: Lent, how: enum { some, every }) !Sig {
            const it = try madeOf(s.ts.get(t));
            const c = try s.q.callable(it.def);
            const moved = if (lent == .given) c.moved else null;
            const def = moved orelse it.def;
            const info = try s.q.coroutine(def);
            const late = try s.boundRegions(c.signature.regions, if (how == .some) .fresh else .every);
            const terms = s.ts.items(try s.land(
                try s.signed(t, try s.ts.list(late)),
                if (how == .some) .fresh else .every,
            ));
            const inputs = terms[0 .. terms.len - 1];
            const awaited = terms[terms.len - 1].term();
            const args = s.ts.items(it.args)[0..try query.arity(s.q, s.ts, it.def)];
            const task = try s.land(
                try s.ts.make(.{ .coroutine = .{ .def = def, .args = try s.ts.list(args) } }),
                .fresh,
            );
            const held = s.ts.items(try s.captured(task));
            const own_captures = s.ts.items(try s.captured(t));
            if (held.len != inputs.len + if (moved != null) own_captures.len else info.taken.len) {
                return error.GapClosureInfo;
            }
            for (inputs, held[0..inputs.len]) |x, y| {
                // Whoever calls the closure proves that what it passes is well formed.
                if (how == .every) try s.implied(x.term(), 0);
                try s.sub(x.term(), y.term());
            }
            if (moved != null) {
                for (own_captures, held[inputs.len..]) |x, y| try s.sub(x.term(), y.term());
            } else for (info.taken, held[inputs.len..]) |from, y| {
                if (from.capture >= own_captures.len) return error.GapClosureInfo;
                var at = own_captures[from.capture].term();
                if (c.kind == .fn_once) {
                    try s.sub(at, y.term());
                    continue;
                }
                // What the borrow cannot outlive: each reference on the way after the last shared one.
                var ends: ArrayList(Node) = .empty;
                try ends.append(s.a, if (lent == .during) lent.during else try s.node());
                for (from.path) |p| switch (p) {
                    .field => |index| at = try s.field(at, 0, index, null),
                    .deref => {
                        if (s.ts.get(at) == .ref) {
                            if (s.ts.get(at).ref.mutability == .not) ends.clearRetainingCapacity();
                            try ends.append(s.a, try s.free(s.ts.get(at).ref.region));
                        }
                        var variant: u32 = 0;
                        at = try s.step(at, .deref, &variant);
                    },
                };
                const k = s.ts.get(y.term());
                if (k != .ref) return error.GapClosureInfo;
                for (ends.items) |n| try s.edge(n, try s.free(k.ref.region));
                try s.relate(at, k.ref.ty, if (k.ref.mutability == .mut) .exact else .co, 0);
            }
            try s.equate(s.ts.items(try s.land(try s.signed(task, .no_args), .fresh))[0].term(), awaited);
            try s.owes(def, try s.hidden(s.ts.get(task)) orelse return error.GapClosureInfo);
            return .{ .inputs = inputs, .output = task, .awaited = awaited };
        }

        /// The types that a closure or a coroutine is made with, with its hidden regions in place.
        fn captured(s: *S, t: T) anyerror!T {
            if (s.captures.get(t)) |known| return known;
            const k = s.ts.get(t);
            var w: Fill = .{ .s = s, .given = try s.hidden(k) orelse return error.GapClosureInfo };
            const it = try madeOf(k);
            const out = try s.land(try fold.subst(s.ts, (try s.filled(&w, it)).captures, it.args), .fresh);
            try s.captures.put(s.a, t, out);
            return out;
        }

        /// Visits the region positions in the order of `Land`. Counts them, or fills them.
        const Fill = struct {
            s: *S,
            given: ?[]const Arg,
            next: usize = 0,
            depth: u32 = 0,

            fn take(w: *Fill) !Arg {
                defer w.next += 1;
                const given = w.given orelse return .of(.region, .re_erased);
                return if (w.next < given.len) given[w.next] else error.GapClosureInfo;
            }

            pub fn visit(w: *Fill, t: T) anyerror!T {
                const s = w.s;
                if (try s.quiet(t)) return t;
                if (w.depth >= max_depth) return error.GapRegionDepth;
                w.depth += 1;
                defer w.depth -= 1;
                switch (s.ts.get(t)) {
                    .re_erased => return (try w.take()).term(),
                    .re_static, .re_infer, .re_bound => return t,
                    .re_param, .re_placeholder => return s.term(unknown),
                    else => {},
                }
                if (s.ts.tag(t) == .fn_ptr) if (try s.bind(t)) |whole| return w.visit(whole);
                const out = try fold.mapChildren(s.ts, t, w);
                var k = s.ts.get(out);
                if (!hides(k)) return out;
                const args = try s.a.alloc(Arg, try s.hiddenCount(k));
                for (args) |*arg| arg.* = try w.take();
                if (w.given == null) return out;
                switch (k) {
                    inline .closure, .coroutine, .coroutine_closure, .alias => |*v| v.args = try solve.concat(
                        s.ts,
                        s.ts.items(v.args),
                        args,
                    ),
                    else => unreachable,
                }
                return s.ts.make(k);
            }
        };

        /// A body type gets new nodes. A declared one keeps what it names.
        pub fn land(s: *S, t: T, erased: Erased) !T {
            var w: Land = .{ .s = s, .erased = erased };
            return w.visit(t);
        }

        const Erased = enum { fresh, unknown, universal, every, eternal };
        const Land = struct {
            s: *S,
            erased: Erased,
            depth: u32 = 0,

            pub fn visit(w: *Land, t: T) anyerror!T {
                const s = w.s;
                // A constant with a name is its value: `[u8; LEN]` and `[u8; 4]` are one type.
                const named = s.ts.flags(t).has_unevaluated;
                // Most terms are quiet, so they are asked first and look in one table.
                if (!named and try s.quiet(t)) return t;
                if (s.landed.contains(t)) return t;
                if (named and s.ts.tag(t) == .ct_unevaluated) {
                    return try @import("../../types/solve/constant.zig").value(s.q, t, s.ts) orelse t;
                }
                if (w.depth >= max_depth) return error.GapRegionDepth;
                w.depth += 1;
                defer w.depth -= 1;
                const interim = s.interim;
                switch (s.ts.get(t)) {
                    .re_erased => return switch (w.erased) {
                        .fresh => s.fresh(),
                        .unknown => s.term(unknown),
                        .universal => s.term(try s.universal()),
                        .every => s.term(try s.placeholder(.lifetime)),
                        .eternal => s.term(static),
                    },
                    .re_static, .re_infer, .re_bound => return t,
                    .re_param, .re_placeholder => return s.term(unknown),
                    else => {},
                }
                if (s.ts.tag(t) == .fn_ptr) if (try s.bind(t)) |whole| return w.visit(whole);
                var out = try fold.mapChildren(s.ts, t, w);
                var k = s.ts.get(out);
                if (hides(k)) {
                    if (try s.hidden(k) == null) switch (k) {
                        inline .closure, .coroutine, .coroutine_closure, .alias => |*v| {
                            const args = try s.a.alloc(Arg, try s.hiddenCount(s.ts.get(out)));
                            for (args) |*arg| arg.* = .of(.region, switch (w.erased) {
                                .universal => try s.term(try s.universal()),
                                .every => try s.term(try s.placeholder(.lifetime)),
                                .fresh, .unknown, .eternal => try s.fresh(),
                            });
                            v.args = try solve.concat(s.ts, s.ts.items(v.args), args);
                            out = try s.ts.make(k);
                        },
                        else => unreachable,
                    };
                } else if (k == .alias and s.ts.flags(out).outer == 0) out = try s.project(out);
                if (s.interim == interim) try s.landed.put(s.a, out, {});
                return out;
            }
        };

        /// The pointer that a closure becomes has a binder, but nothing says what is
        /// bound there. When each erased input lifetime can be one bound
        /// lifetime, it is: a local's type may be any that its uses accept.
        fn bind(s: *S, t: T) !?T {
            var k = s.ts.get(t).fn_ptr;
            // `for<'a> fn(&'a T, &'static T)` says it: what is erased there is not bound.
            if (k.regions == 0 or s.ts.flags(k.sig).outer != 0) return null;
            var sig = s.ts.get(k.sig).sig;
            const tys = try s.a.dupe(Arg, s.ts.items(sig.tys));
            var w: Bind = .{ .s = s };
            for (tys) |*arg| {
                // An erased lifetime of the result could be any of them.
                if (w.next != k.regions and arg == &tys[tys.len - 1]) return null;
                arg.* = .of(arg.sort, try w.visit(arg.term()));
            }
            if (w.next != k.regions) return null;
            sig.tys = try s.ts.list(tys);
            k.sig = try s.ts.make(.{ .sig = sig });
            return try s.ts.make(.{ .fn_ptr = k });
        }

        const Bind = struct {
            s: *S,
            depth: u32 = 0,
            next: u32 = 0,

            pub fn visit(w: *Bind, t: T) anyerror!T {
                const ts = w.s.ts;
                if (try w.s.quiet(t)) return t;
                if (t == T.re_erased) {
                    defer w.next += 1;
                    return ts.make(.{ .re_bound = .{ .depth = w.depth, .index = w.next } });
                }
                const enters: u32 = switch (ts.get(t)) {
                    .list, .prim => 0,
                    // What an inner binder holds is its own.
                    inline .fn_ptr, .dynamic => |v| if (v.regions != 0) return t else 1,
                    inline else => |v| @intFromBool(@hasField(@TypeOf(v), "regions")),
                };
                w.depth += enters;
                defer w.depth -= enters;
                return fold.mapChildren(ts, t, w);
            }
        };

        /// Back to a term of the solver.
        fn erase(s: *S, t: T) anyerror!T {
            const f = s.ts.flags(t);
            if (!f.has_infer and !f.has_region) return t;
            if (s.erasures.get(t)) |known| return known;
            const out: T = switch (s.ts.tag(t)) {
                .re_infer, .re_static, .re_param => .re_erased,
                .re_bound => t,
                else => blk: {
                    var k = s.ts.get(t);
                    if (try s.hidden(k)) |own_args| switch (k) {
                        inline .closure, .coroutine, .coroutine_closure, .alias => |*v| {
                            const args = s.ts.items(v.args);
                            v.args = try s.ts.list(args[0 .. args.len - own_args.len]);
                            break :blk try s.erase(try s.ts.make(k));
                        },
                        else => unreachable,
                    };
                    var w: Erase = .{ .s = s };
                    break :blk try fold.mapChildren(s.ts, t, &w);
                },
            };
            try s.erasures.put(s.a, t, out);
            return out;
        }

        const Erase = struct {
            s: *S,

            pub fn visit(w: *Erase, t: T) anyerror!T {
                return w.s.erase(t);
            }
        };

        /// Like `erase`, but keeps `'static` intact so `auto.holds` can use known static arguments.
        fn eraseVague(s: *S, t: T) anyerror!T {
            var w: EraseVague = .{ .s = s };
            return w.visit(t);
        }

        const EraseVague = struct {
            s: *S,
            depth: usize = 0,

            pub fn visit(w: *EraseVague, t: T) anyerror!T {
                const s = w.s;
                const f = s.ts.flags(t);
                if (!f.has_infer and !f.has_region) return t;
                if (w.depth >= max_depth) return error.GapRegionDepth;
                w.depth += 1;
                defer w.depth -= 1;
                return switch (s.ts.tag(t)) {
                    .re_static, .re_bound => t,
                    .re_infer, .re_param => .re_erased,
                    else => blk: {
                        var k = s.ts.get(t);
                        if (try s.hidden(k)) |own_args| switch (k) {
                            inline .closure, .coroutine, .coroutine_closure, .alias => |*v| {
                                const args = s.ts.items(v.args);
                                v.args = try s.ts.list(args[0 .. args.len - own_args.len]);
                                break :blk try w.visit(try s.ts.make(k));
                            },
                            else => unreachable,
                        };
                        break :blk try fold.mapChildren(s.ts, t, w);
                    },
                };
            }
        };

        /// Every free node of a type, and which way it may move.
        fn positions(s: *S, t: T, w: Way, list: *ArrayList(Position), above: usize) anyerror!void {
            if (w == .unused or try s.quiet(t)) return;
            if (above >= max_depth) return error.GapRegionDepth;
            const depth = above + 1;
            switch (s.ts.get(t)) {
                .re_infer, .re_static, .re_erased => try list.append(s.a, .{ .node = try s.free(t), .way = w }),
                .ref => |r| {
                    try s.positions(r.region, w, list, depth);
                    try s.positions(r.ty, if (r.mutability == .mut) .exact else w, list, depth);
                },
                .ptr => |p| try s.positions(p.ty, if (p.mutability == .mut) .exact else w, list, depth),
                inline .slice, .array => |x| try s.positions(x.elem, w, list, depth),
                .pattern => |x| try s.positions(x.ty, w, list, depth),
                .tuple => |x| for (s.ts.items(x.elems)) |arg| try s.positions(arg.term(), w, list, depth),
                .adt => |x| {
                    const ways = try variance.of(s.a, s.ts, s.q, s.cache, x.def);
                    for (s.ts.items(x.args), 0..) |arg, i| try s.positions(arg.term(), w.of(ways.at(i)), list, depth);
                },
                .list => |args| for (args) |arg| try s.positions(arg.term(), .exact, list, depth),
                .sig => |x| {
                    const tys = s.ts.items(x.tys);
                    for (tys, 1..) |arg, i| try s.positions(arg.term(), if (i == tys.len) w else w.flip(), list, depth);
                },
                .fn_ptr => |x| try s.positions(x.sig, w, list, depth),
                .dynamic => |x| {
                    try s.positions(x.region, w, list, depth);
                    try s.positions(x.preds, .exact, list, depth);
                },
                .exists_projection => |x| {
                    try s.positions(x.args, .exact, list, depth);
                    try s.positions(x.term.term(), .exact, list, depth);
                },
                .alias => |x| {
                    if (s.living and x.kind != .free) {
                        if (try s.only(try s.lasts(t))) |r| {
                            if (r != static) try list.append(s.a, .{ .node = r, .way = .exact });
                            return;
                        }
                    }
                    try s.positions(x.args, .exact, list, depth);
                },
                inline .fn_def,
                .closure,
                .coroutine,
                .coroutine_closure,
                .exists_trait,
                .ct_unevaluated,
                => |x| try s.positions(
                    x.args,
                    .exact,
                    list,
                    depth,
                ),
                else => {},
            }
        }

        /// The lifetimes that must hold while a value of this type can be used. `impl Tr + 'a` is
        /// valid for all of `'a` whatever it captures.
        pub fn live(s: *S, t: T) ![]const Position {
            s.living = true;
            defer s.living = false;
            return s.all(t);
        }

        fn only(s: *S, regions: []const T) !?Node {
            var one: ?Node = null;
            for (regions) |r| {
                const n = try s.free(r);
                if (n == static) return n;
                if (one != null and one.? != n) return null;
                one = n;
            }
            return one;
        }

        pub fn all(s: *S, t: T) ![]const Position {
            var list: ArrayList(Position) = .empty;
            try s.positions(t, .co, &list, 0);
            return list.items;
        }

        /// Nothing is known about how these terms relate.
        fn lose(s: *S, terms: []const T) !void {
            for (terms) |t| try s.tie(t, unknown);
        }

        /// These terms share one lifetime.
        fn tie(s: *S, t: T, n: Node) !void {
            const before = s.guess;
            defer s.guess = before;
            s.guess = true;
            for (try s.all(t)) |p| try s.both(p.node, n);
        }

        /// A generic type of the owner as something that must outlive.
        fn subject(s: *S, t: T) !Node {
            const slot = try s.subjects.getOrPut(s.a, t);
            if (slot.found_existing) return slot.value_ptr.*;
            const n = try s.universal();
            slot.value_ptr.* = n;
            const erased = try s.erase(t);
            s.rigid.items[s.rigid.items.len - 1].subject = if ((try s.all(erased)).len == 0) erased else t;
            const k = s.ts.get(t);
            if (k == .alias and k.alias.kind == .projection) {
                const at = s.rigid.items.len - 1;
                const args = try s.node();
                s.rigid.items[at].args = args;
                const out = s.out;
                const guess = s.guess;
                defer s.out = out;
                defer s.guess = guess;
                s.out = .hard;
                s.guess = false;
                try s.outlive(k.alias.args, args, 0);
            }
            return n;
        }

        // Relations.

        pub fn sub(s: *S, from: T, to: T) !void {
            const p = s.ts.get(from);
            const k = s.ts.get(to);
            // Nothing can replace an unsized value, so even behind `&mut` its
            // bound can shrink: the language coerces it, and erased types hide that.
            if (p == .ref and
                k == .ref and
                p.ref.mutability == k.ref.mutability and
                s.ts.tag(p.ref.ty) == .dynamic and
                s.ts.tag(k.ref.ty) == .dynamic)
            {
                try s.relate(p.ref.region, k.ref.region, .co, 0);
                return s.relate(p.ref.ty, k.ref.ty, .co, 0);
            }
            if (p == .ptr and k == .ptr and s.ts.tag(p.ptr.ty) == .dynamic and s.ts.tag(k.ptr.ty) == .dynamic) {
                return s.relate(p.ptr.ty, k.ptr.ty, .co, 0);
            }
            // And for an object at the end of a struct: `&RefCell<dyn Tr>`.
            if (from != to and
                (p == .ref and k == .ref and p.ref.mutability == k.ref.mutability and try s.objectEnd(p.ref.ty) or
                    p == .ptr and k == .ptr and try s.objectEnd(p.ptr.ty))) return s.unsize(from, to, 0);
            // The same through a wrapper that coerces as its pointer does: `Pin<&mut dyn Tr>`.
            if (from != to and p == .adt and k == .adt and p.adt.def == k.adt.def and try s.wraps(from, 0)) {
                if (s.q.lang(.coerce_unsized)) |tr|
                    if (try s.select(tr, try s.ts.list(&.{ .of(.ty, from), .of(.ty, to) }), 0) != null) return;
            }
            try s.relate(from, to, .co, 0);
        }

        /// Whether an argument of this type is a reference to an object, or such a type itself.
        fn wraps(s: *S, t: T, depth: usize) !bool {
            if (depth == 8) return false;
            for (s.ts.items(s.ts.get(t).adt.args)) |arg| {
                if (arg.sort == .ty) switch (s.ts.get(arg.term())) {
                    .ref => |v| if (s.ts.tag(v.ty) == .dynamic) return true,
                    .adt => if (try s.wraps(arg.term(), depth + 1) or try s.objectEnd(arg.term())) return true,
                    else => {},
                };
            }
            return false;
        }

        /// Whether this is a struct with an object at its end.
        fn objectEnd(s: *S, t: T) !bool {
            var at = t;
            for (0..max_depth) |i| switch (s.ts.get(at)) {
                .dynamic => return i != 0,
                .adt => |v| {
                    // The object is always an argument, and most types have none.
                    for (s.ts.items(v.args)) |arg| {
                        if (arg.sort == .ty and (s.ts.tag(arg.term()) == .dynamic or s.ts.tag(arg.term()) == .adt)) {
                            break;
                        }
                    } else return false;
                    const info = try s.q.adt(v.def);
                    if (info.kind != .struct_ or info.variants[0].fields.len == 0) return false;
                    at = try s.field(at, 0, @intCast(info.variants[0].fields.len - 1), null);
                },
                else => return false,
            };
            return false;
        }

        fn equate(s: *S, x: T, y: T) !void {
            try s.relate(x, y, .exact, 0);
        }

        fn relate(s: *S, x: T, y: T, w: Way, above: usize) anyerror!void {
            if (x == y or w == .unused) return;
            if (above >= max_depth) return error.GapRegionDepth;
            if (try s.quiet(x) and try s.quiet(y)) return;
            const depth = above + 1;
            const p = s.ts.get(x);
            const k = s.ts.get(y);
            if (p == .prim and p.prim == .never or p == .err or k == .err) return;
            switch (p) {
                .re_infer, .re_static, .re_erased, .re_bound, .re_param => {
                    const from = s.id(x);
                    const to = s.id(y);
                    if (from == null and to == null) return;
                    // Only one side knows the binder.
                    if (from == null or to == null) return s.lose(&.{if (from == null) y else x});
                    if (@backingInt(w) & 1 != 0) try s.edge(from.?, to.?);
                    if (@backingInt(w) & 2 != 0) try s.edge(to.?, from.?);
                    return;
                },
                else => {},
            }
            const elem = [2]?T{ element(p), element(k) };
            if (elem[0] != null and elem[1] != null) return s.relate(elem[0].?, elem[1].?, w, depth);
            if (k == .alias and
                k.alias.kind == .opaque_ and
                !(p == .alias and p.alias.def == k.alias.def) and
                query.defines(s.q, s.b.owner, k.alias.def))
                return s.define(x, k.alias.def, k.alias.args);
            if (p == .alias and p.alias.kind == .opaque_ and k != .alias)
                if (try s.instanceValue(p.alias, y)) |revealed| return s.relate(revealed, y, .exact, depth);
            if (meta.activeTag(p) != meta.activeTag(k)) return s.differ(x, y);
            switch (p) {
                .ref => |r| {
                    if (r.mutability != k.ref.mutability) return s.differ(x, y);
                    try s.relate(r.region, k.ref.region, w, depth);
                    try s.relate(r.ty, k.ref.ty, if (r.mutability == .mut) .exact else w, depth);
                },
                .ptr => |r| try s.relate(
                    r.ty,
                    k.ptr.ty,
                    if (r.mutability == .mut or k.ptr.mutability == .mut) .exact else w,
                    depth,
                ),
                .pattern => |v| try s.relate(v.ty, k.pattern.ty, w, depth),
                .tuple => |v| try s.lists(v.elems, k.tuple.elems, w, x, y, depth),
                .adt => |v| {
                    if (v.def != k.adt.def) return s.differ(x, y);
                    const ways = try variance.of(s.a, s.ts, s.q, s.cache, v.def);
                    const left = s.ts.items(v.args);
                    const right = s.ts.items(k.adt.args);
                    if (left.len != right.len) return s.differ(x, y);
                    for (left, right, 0..) |a, b, i| {
                        if (a.sort != .const_) try s.relate(a.term(), b.term(), w.of(ways.at(i)), depth);
                    }
                },
                .fn_ptr => |v| {
                    if (@backingInt(w) & 1 != 0) try s.function(v, k.fn_ptr, x, y, w == .exact, depth);
                    if (@backingInt(w) & 2 != 0) try s.function(k.fn_ptr, v, x, y, w == .exact, depth);
                },
                .dynamic => |v| {
                    try s.relate(v.region, k.dynamic.region, w, depth);
                    if (@backingInt(w) & 1 != 0) try s.object(v, k.dynamic, x, y, depth);
                    if (@backingInt(w) & 2 != 0 and v.regions + k.dynamic.regions != 0) {
                        try s.object(k.dynamic, v, x, y, depth);
                    }
                },
                .list => try s.lists(x, y, w, x, y, depth),
                .param => try s.differ(x, y),
                .exists_trait => |v| {
                    if (v.trait != k.exists_trait.trait) return s.differ(x, y);
                    try s.lists(v.args, k.exists_trait.args, .exact, x, y, depth);
                },
                .exists_projection => |v| {
                    if (v.def != k.exists_projection.def) return s.differ(x, y);
                    try s.lists(v.args, k.exists_projection.args, .exact, x, y, depth);
                    try s.relate(v.term.term(), k.exists_projection.term.term(), .exact, depth);
                },
                inline .alias, .fn_def, .closure, .coroutine, .coroutine_closure => |v, tag| {
                    const other = @field(k, @tagName(tag));
                    if (v.def != other.def) return s.differ(x, y);
                    try s.lists(v.args, other.args, .exact, x, y, depth);
                },
                else => {},
            }
        }

        /// An instance sees the concrete result of a call. The erased regions
        /// of its definition can name any of its captured lifetimes. Relate
        /// those before substitution: a lifetime inside T belongs to T alone.
        fn instanceValue(s: *S, alias: @FieldType(ty.Kind, "alias"), concrete: T) !?T {
            if (s.args == T.no_args) return null;
            const owner = query.definer(s.q, alias.def) orelse return null;
            if (s.q.kind(owner) != .fn_ and s.q.kind(owner) != .assoc_fn) return null;
            if (s.q.parent(owner)) |p| if (s.q.kind(p) == .trait) return null;
            const args = try query.front(s.q, s.ts, alias.def, alias.args);
            const template = try s.q.revealed(alias.def);
            if (s.ts.flags(template).has_alias) return null;
            const given = try fold.subst(s.ts, template, args);
            if (try s.erase(given) != try s.erase(concrete)) return null;
            const revealed = try s.land(template, .fresh);
            const mixed = try s.node();
            for (s.ts.items(args)) |arg| if (arg.sort == .region) try s.tie(arg.term(), mixed);
            try s.tie(revealed, mixed);
            return try fold.subst(s.ts, revealed, args);
        }

        /// `t` is the value of an opaque type that the body's own result declares.
        fn define(s: *S, t: T, def: Def, args: ty.List) !void {
            const entry = try s.hidden_types.getOrPut(s.a, def);
            if (entry.found_existing) return s.equate(t, entry.value_ptr.*);
            // A bound can name the type itself, so the value comes first.
            entry.value_ptr.* = t;
            // Its user sees only the bounds, so nothing else asks whether it is well formed.
            try s.formed(t, 0);
            const own_args = try query.front(s.q, s.ts, def, args);
            var from: ArrayList(Node) = .empty;
            for (s.ts.items(own_args)) |arg| {
                if (arg.sort == .region) {
                    const n = try s.free(arg.term());
                    if (n != unknown) try from.append(s.a, n);
                }
            }
            var choose: Choose = .{ .s = s, .from = from.items };
            _ = try choose.visit(t);
            var w: Defined = .{ .s = s };
            for (try s.q.itemBounds(def), 0..) |bound, i| {
                if (outlives.is(s.ts, bound)) if (s.paid) |paid|
                    try paid.put(
                        s.a,
                        .{ .def = def, .need = .{ .predicate = @intCast(i) }, .args = try s.erase(own_args) },
                        {},
                    );
                try s.prove(try w.visit(try fold.subst(s.ts, bound, own_args)), 0);
            }
        }

        const Defined = struct {
            s: *S,

            pub fn visit(w: *Defined, t: T) anyerror!T {
                const s = w.s;
                if (!s.ts.flags(t).has_alias) return t;
                const k = s.ts.get(t);
                if (k == .alias) if (s.hidden_types.get(k.alias.def)) |known| return known;
                return fold.mapChildren(s.ts, t, w);
            }
        };
        const Choose = struct {
            s: *S,
            from: []const Node,
            depth: u32 = 0,

            pub fn visit(w: *Choose, t: T) anyerror!T {
                const s = w.s;
                if (try s.quiet(t)) return t;
                if (w.depth >= max_depth) return error.GapRegionDepth;
                w.depth += 1;
                defer w.depth -= 1;
                switch (s.ts.get(t)) {
                    .re_infer => |v| try s.choices.append(s.a, .{ .node = v.id, .from = w.from }),
                    // The last hidden region joins all captures, and each of them chooses for itself.
                    .closure, .coroutine, .coroutine_closure => _ = try w.visit(try s.captured(t)),
                    .alias => |v| _ = try w.visit(try query.front(s.q, s.ts, v.def, v.args)),
                    else => return fold.mapChildren(s.ts, t, w),
                }
                return t;
            }
        };

        fn element(k: ty.Kind) ?T {
            return switch (k) {
                inline .slice, .array => |v| v.elem,
                else => null,
            };
        }

        fn lists(s: *S, a: ty.List, b: ty.List, w: Way, x: T, y: T, depth: usize) !void {
            const left = s.ts.items(a);
            const right = s.ts.items(b);
            if (left.len != right.len) return s.differ(x, y);
            for (left, right) |u, v| try s.relate(u.term(), v.term(), w, depth);
        }

        /// One side is a generic type that this instance of the body knows, or
        /// the two shapes have nothing in common.
        fn differ(s: *S, x: T, y: T) !void {
            var at: ?Node = null;
            var hides_value = false;
            for ([_]T{ x, y }) |t| switch (s.ts.get(t)) {
                .param => at = try s.subject(t),
                .alias => |v| if (v.kind != .opaque_) {
                    at = try s.subject(t);
                } else {
                    hides_value = true;
                },
                else => {},
            };
            // An instance has the value of an opaque type, and a signature still has the type. The function that
            // made it proved that each lifetime in the value is one that the type captures, or the static one. Which
            // one, nothing here says, so they are all one, and that one is no other lifetime of the body.
            if (at == null and hides_value) at = try s.node();
            for ([_]T{ x, y }) |t| try s.tie(t, at orelse unknown);
        }

        /// What stands for a bound lifetime: one to choose, any at all, or the longest, which is
        /// the strongest reading of a bound that names it on the right only. `typed` is any at all in
        /// the binder of a type, which promises nothing about it, not even that the type is well formed.
        const Opening = enum { fresh, universal, every, typed, static };

        fn open(s: *S, t: T, regions: u32, how: Opening) !T {
            if (regions == 0) return t;
            return fold.open(s.ts, t, try s.ts.list(try s.boundRegions(regions, how)));
        }

        fn boundRegions(s: *S, regions: u32, how: Opening) ![]const Arg {
            const args = try s.a.alloc(Arg, regions);
            for (args) |*arg| {
                arg.* = .of(.region, try s.term(switch (how) {
                    .fresh => try s.node(),
                    .universal => try s.universal(),
                    .every => try s.placeholder(.lifetime),
                    .typed => try s.placeholder(.mismatched),
                    .static => static,
                }));
            }
            return args;
        }

        /// For a type of the body: a projection in it that named the binder has a value only now.
        fn unbind(s: *S, t: T, regions: u32, how: Opening) !T {
            return if (regions == 0) t else s.land(try s.open(t, regions, how), .unknown);
        }

        /// The inputs and the output of `to`, for any lifetimes that it binds. When neither side has a free
        /// lifetime, no node of the body can take part, so every such use shares one opening: a table of
        /// a thousand handlers has the placeholders of one.
        fn called(s: *S, to: @FieldType(ty.Kind, "fn_ptr"), from: T) ![]const Arg {
            const shared = to.regions != 0 and s.closed(to.sig) and s.closed(from);
            const known = if (shared) s.openings.get(to.sig) else null;
            const opened = known orelse try s.unbind(to.sig, to.regions, .typed);
            if (shared and known == null) try s.openings.put(s.a, to.sig, opened);
            return s.ts.items(s.ts.get(opened).sig.tys);
        }

        /// Of a landed type: nothing in it names a lifetime of the body.
        fn closed(s: *S, t: T) bool {
            const f = s.ts.flags(t);
            return !f.has_infer and !f.has_alias and !f.has_param;
        }

        /// `from` serves wherever `to` is called. `exact`: `for<'a> fn(&'a u8, &'a u8)` and `for<'a, 'b> fn(&'a u8, &'b
        /// u8)` are subtypes of each other and yet two types, so equality is asked of every part in both directions.
        fn function(
            s: *S,
            from: @FieldType(ty.Kind, "fn_ptr"),
            to: @FieldType(ty.Kind, "fn_ptr"),
            x: T,
            y: T,
            exact: bool,
            depth: usize,
        ) !void {
            const wanted = try s.called(to, x);
            const given = s.ts.items(s.ts.get(try s.unbind(from.sig, from.regions, .fresh)).sig.tys);
            if (wanted.len != given.len) return s.differ(x, y);
            for (given, wanted, 1..) |a, b, i| {
                try s.relate(a.term(), b.term(), if (exact) .exact else if (i == given.len) .co else .contra, depth);
            }
        }

        fn object(
            s: *S,
            from: @FieldType(ty.Kind, "dynamic"),
            to: @FieldType(ty.Kind, "dynamic"),
            x: T,
            y: T,
            depth: usize,
        ) !void {
            const wanted = try s.unbind(to.preds, to.regions, .typed);
            const given = try s.unbind(from.preds, from.regions, .fresh);
            try s.lists(given, wanted, .exact, x, y, depth);
        }

        /// Everything that `t` may hold outlives `r`.
        fn outlive(s: *S, t: T, r: Node, above: usize) anyerror!void {
            if (above >= max_depth) return error.GapRegionDepth;
            const depth = above + 1;
            const f = s.ts.flags(t);
            if (!f.has_param and try s.quiet(t)) return;
            switch (s.ts.get(t)) {
                .re_infer, .re_static, .re_erased => try s.edge(try s.free(t), r),
                .param => try s.edge(try s.subject(t), r),
                .alias => |v| {
                    const own_bounds: []const T = if (v.kind == .free) &.{} else try s.lasts(t);
                    for (own_bounds) |region| if (try s.free(region) == static) return;
                    if (v.kind == .projection and s.promised.contains(try s.erase(t)))
                        return s.due.append(s.a, .{ .t = t, .to = r, .at = s.at, .out = s.out, .guess = s.guess });
                    if (own_bounds.len != 0) return s.edge(try s.free(own_bounds[0]), r);
                    // The body around a closure may know this of the value and not of the arguments.
                    if (v.kind == .projection and (try s.all(t)).len == 0) return s.edge(try s.subject(t), r);
                    try s.outlive(v.args, r, depth);
                },
                // A constant holds no loan, whatever computes it.
                .ct_unevaluated => {},
                // Generics that no capture mentions do not matter.
                .closure, .coroutine, .coroutine_closure => try s.outlive(try s.captured(t), r, depth),
                else => {
                    var w: Outlive = .{ .s = s, .r = r, .depth = depth };
                    _ = try fold.mapChildren(s.ts, t, &w);
                },
            }
        }

        /// A projection that must outlive `to`, where a promise names the same one with some lifetimes.
        /// Whether they are the ones here, only the equalities of the whole body say.
        const Due = struct { t: T, to: Node, at: @FieldType(Edge, "at"), out: @FieldType(S, "out"), guess: bool };

        fn decide(s: *S) !void {
            if (s.due.items.len == 0) return;
            var edges: AutoHashMapUnmanaged([2]Node, void) = .empty;
            const same = try s.a.alloc(Node, s.nodes);
            for (same, 0..) |*n, own_node| n.* = @intCast(own_node);
            for ([_][]const Edge{ s.hard.items, s.returned.items }) |list| {
                for (list) |e| {
                    if (e.guess or e.from == unknown or e.to == unknown) continue;
                    try edges.put(s.a, .{ e.from, e.to }, {});
                    if (edges.contains(.{ e.to, e.from })) same[root(same, e.from)] = root(same, e.to);
                }
            }
            // Its arguments can add another.
            var i: usize = 0;
            while (i < s.due.items.len) : (i += 1) {
                const due = s.due.items[i];
                s.at = due.at;
                s.out = due.out;
                s.guess = due.guess;
                const mine = try s.all(due.t);
                for (s.promised.get(try s.erase(due.t)).?.items) |t| {
                    const theirs = try s.all(t);
                    if (mine.len != theirs.len) continue;
                    for (mine, theirs) |x, y| {
                        if (x.node == unknown or root(same, x.node) != root(same, y.node)) break;
                    } else {
                        const own_node = try s.subject(t);
                        try s.edge(own_node, due.to);
                        // Its declaration can promise more than the caller does, about any lifetime that
                        // the body makes equal: where it may not, that is a fault of its own.
                        for (try s.lasts(t)) |bound| {
                            const named = try s.free(bound);
                            if (named >= same.len) continue;
                            const n = root(same, named);
                            if (n == root(same, static)) {
                                try s.known.append(s.a, .{ .at = s.at, .from = own_node, .to = static });
                            }
                            for (s.rigid.items) |other| {
                                if (other.node != unknown and
                                    other.node < same.len and
                                    other.node != own_node and
                                    root(same, other.node) == n)
                                    try s.known.append(s.a, .{ .at = s.at, .from = own_node, .to = other.node });
                            }
                        }
                        break;
                    }
                } else {
                    // What its declaration says holds for any lifetimes.
                    const own_bounds = try s.lasts(due.t);
                    if (own_bounds.len != 0) {
                        try s.edge(try s.free(own_bounds[0]), due.to);
                        continue;
                    }
                    s.guess = true;
                    try s.outlive(s.ts.get(due.t).alias.args, due.to, 0);
                }
            }
            s.guess = false;
        }

        fn root(same: []Node, n: Node) Node {
            var at = n;
            while (same[at] != at) : (at = same[at]) same[at] = same[same[at]];
            return at;
        }

        const Outlive = struct {
            s: *S,
            r: Node,
            depth: usize,

            pub fn visit(w: *Outlive, t: T) anyerror!T {
                try w.s.outlive(t, w.r, w.depth);
                return t;
            }
        };

        /// What a type owes for being written: its bounds, and `T: 'r` in `&'r T`.
        fn formed(s: *S, t: T, above: usize) anyerror!void {
            if (above >= max_depth) return error.GapRegionDepth;
            // A parameter can stand for a type with lifetimes, and a debt can ask about it.
            const generic = s.paid != null and (s.ts.flags(t).has_param or s.ts.flags(t).has_alias);
            if (!generic and !s.thorough and try s.quiet(t)) return;
            if (s.ts.tag(t) == .param) return;
            // The language asks nothing about a type that names a binder.
            if (s.ts.flags(t).outer == 0) switch (s.ts.get(t)) {
                .ref => |v| try s.outlive(v.ty, try s.free(v.region), 0),
                .adt => |v| try s.demand(v.def, v.args, 0),
                .dynamic => |v| for (try s.kept(t)) |r| try s.edge(try s.free(v.region), try s.free(r)),
                else => {},
            };
            var w: Formed = .{ .s = s, .depth = above + 1 };
            _ = try fold.mapChildren(s.ts, t, &w);
        }

        const Formed = struct {
            s: *S,
            depth: usize,

            pub fn visit(w: *Formed, t: T) anyerror!T {
                try w.s.formed(t, w.depth);
                return t;
            }
        };

        // Bounds.

        fn spend(s: *S) !void {
            if (s.budget == 0) return error.GapRegionGoals;
            s.budget -= 1;
        }

        /// The predicates, and what each one implies through supertraits.
        fn rows(s: *S, preds: []const T) ![]const Row {
            var set: std.array_hash_map.Auto(T, void) = .empty;
            var list: ArrayList(Row) = .empty;
            for (preds) |p| try set.put(s.a, p, {});
            var i: usize = 0;
            while (i < set.count()) : (i += 1) {
                if (i == evidence.long and try evidence.endless(s.a, s.ts, s.q, preds)) return error.BoundOverflow;
                const p = set.keys()[i];
                const k = s.ts.get(p);
                const def = switch (k) {
                    inline .each_field, .is_trait => |v| v.trait,
                    .is_projection => |v| v.def,
                    else => continue,
                };
                // Binders open again for each use; any opening erases the same.
                const args = switch (s.ts.get(try s.instantiate(p, .fresh))) {
                    inline .each_field, .is_trait, .is_projection => |v| v.args,
                    else => unreachable,
                };
                try list.append(s.a, .{ .pred = p, .def = def, .erased = try s.erase(args) });
                if (k != .is_trait or k.is_trait.polarity != .positive) continue;
                for (try s.q.superPredicates(def)) |sup| switch (s.ts.tag(sup)) {
                    .is_trait, .is_projection => try set.put(s.a, try evidence.implied(s.ts, k.is_trait, sup), {}),
                    else => {},
                };
            }
            return list.items;
        }

        fn instantiate(s: *S, pred: T, how: Opening) !T {
            var k = s.ts.get(pred);
            switch (k) {
                inline .is_trait, .is_projection, .outlives_region, .outlives_ty => |*p| {
                    if (p.regions == 0) return pred;
                    // One list, so that all fields see the same regions.
                    const names = comptime meta.fieldNames(@TypeOf(p.*));
                    var buf: [names.len]Arg = undefined;
                    var n: usize = 0;
                    inline for (names) |name| {
                        const v = @field(p.*, name);
                        if (@TypeOf(v) == T) buf[n] = .of(.ty, v) else if (@TypeOf(v) == Arg) buf[n] = v else continue;
                        n += 1;
                    }
                    const out = s.ts.items(try s.open(try s.ts.list(buf[0..n]), p.regions, how));
                    p.regions = 0;
                    n = 0;
                    inline for (names) |name| {
                        const v = &@field(p.*, name);
                        if (@TypeOf(v.*) == T) {
                            v.* = out[n].term();
                        } else if (@TypeOf(v.*) == Arg) {
                            v.* = out[n];
                        } else {
                            continue;
                        }
                        n += 1;
                    }
                    return s.ts.make(k);
                },
                else => return pred,
            }
        }

        const Found = union(enum) { nothing, several: Reading, one: T };
        /// `Field: Group<Scalar = Self> + MulAssign<Self::Scalar>` is a bound by `MulAssign<Self>` too.
        const Reading = enum { written, meant };

        fn fits(s: *S, row: Row, kind: ty.Tag, def: Def, erased: T, how: Reading) !bool {
            if (row.def != def or s.ts.tag(row.pred) != kind) return false;
            return switch (how) {
                .written => row.erased == erased,
                .meant => s.ts.flags(row.erased).has_alias and try s.meaning(row) == erased,
            };
        }

        /// The declared fact with these arguments, up to regions.
        fn find(s: *S, list: []const Row, kind: ty.Tag, def: Def, erased: T) !Found {
            for ([_]Reading{ .written, .meant }) |how| {
                var hit: ?T = null;
                for (list) |row| {
                    if (!try s.fits(row, kind, def, erased, how)) continue;
                    if (hit) |p| if (!s.agree(p, row.pred)) return .{ .several = how };
                    hit = row.pred;
                }
                if (hit) |p| return .{ .one = try s.landPred(try s.instantiate(p, .fresh)) };
            }
            return .nothing;
        }

        /// The arguments of a bound with the values of the projections in them, without lifetimes.
        fn meaning(s: *S, row: Row) !T {
            const slot = try s.meanings.getOrPut(s.a, row.pred);
            if (slot.found_existing) return slot.value_ptr.*;
            // Finding such a value can ask for this bound.
            slot.value_ptr.* = row.erased;
            const interim = s.interim;
            const out = try s.erase(switch (s.ts.get(try s.landPred(try s.instantiate(row.pred, .fresh)))) {
                inline .each_field, .is_trait, .is_projection => |v| v.args,
                else => unreachable,
            });
            if (s.interim == interim) try s.meanings.put(s.a, row.pred, out) else _ = s.meanings.remove(row.pred);
            return out;
        }

        /// A projection has one value, so several bounds that give it one all name that one.
        fn joined(s: *S, list: []const Row, def: Def, args: T, erased: T, how: Reading) !T {
            var value_: ?T = null;
            const before = s.guess;
            defer s.guess = before;
            for (list) |row| {
                if (!try s.fits(row, .is_projection, def, erased, how)) continue;
                const p = s.ts.get(try s.landPred(try s.instantiate(row.pred, .fresh))).is_projection;
                try s.equate(p.args, args);
                if (value_) |known| try s.equate(p.term.term(), known) else value_ = p.term.term();
                s.guess = true;
            }
            return value_.?;
        }

        /// Constness does not change what a bound says about lifetimes.
        fn agree(s: *S, x: T, y: T) bool {
            if (x == y) return true;
            const p = s.ts.get(x);
            const k = s.ts.get(y);
            return p == .is_trait and
                k == .is_trait and
                p.is_trait.args == k.is_trait.args and
                p.is_trait.regions == k.is_trait.regions and
                p.is_trait.polarity == k.is_trait.polarity;
        }

        fn landPred(s: *S, p: T) !T {
            var k = s.ts.get(p);
            switch (k) {
                inline .each_field, .is_trait => |*v| v.args = try s.land(v.args, .unknown),
                .is_projection => |*v| {
                    v.args = try s.land(v.args, .unknown);
                    v.term = .of(v.term.sort, try s.land(v.term.term(), .unknown));
                },
                else => return p,
            }
            return s.ts.make(k);
        }

        /// What an opaque type, a projection or an object says about itself.
        fn own(s: *S, t: T) ![]const Row {
            if (s.sources.get(t)) |known| return known;
            var preds: ArrayList(T) = .empty;
            switch (s.ts.get(t)) {
                .alias => |v| {
                    const args = try query.front(s.q, s.ts, v.def, v.args);
                    for (try s.q.itemBounds(v.def)) |p| try preds.append(s.a, try fold.subst(s.ts, p, args));
                },
                .dynamic => |v| for (s.ts.items(v.preds)) |p|
                    try preds.append(s.a, try evidence.existential(s, t, p.term(), v.regions)),
                else => {},
            }
            var list = try s.rows(preds.items);
            // The value written in an object's type comes first and hides the one of a supertrait,
            // which is owed only where the object is made.
            if (s.ts.tag(t) == .dynamic) {
                var once: ArrayList(Row) = .empty;
                next: for (list) |row| {
                    const k = s.ts.get(row.pred);
                    if (k == .is_projection) {
                        for (once.items) |old| {
                            if (old.def == row.def) {
                                const p = s.ts.get(old.pred).is_projection;
                                if (p.args == k.is_projection.args and p.regions == k.is_projection.regions) {
                                    continue :next;
                                }
                            }
                        }
                    }
                    try once.append(s.a, row);
                }
                list = once.items;
            }
            // `impl Tr` with `trait Tr: P<Out: Q>` says that its `Out` is `Q`.
            if (s.ts.tag(t) == .alias and s.ts.get(t).alias.kind == .projection) {
                const base = s.ts.items(s.ts.get(t).alias.args)[0];
                if (base.sort == .ty and hasOwn(s.ts.get(base.term()))) {
                    var both_lists: ArrayList(Row) = .empty;
                    try both_lists.appendSlice(s.a, list);
                    const self = try s.erase(t);
                    for (try s.own(base.term())) |row| {
                        if (s.ts.items(row.erased)[0].term() == self) try both_lists.append(s.a, row);
                    }
                    list = both_lists.items;
                }
            }
            try s.sources.put(s.a, t, list);
            return list;
        }

        /// Whether impls prove this of an instance, whatever lifetimes are in its types. Then it needs no bound of the
        /// owner. There `B: Alloc` and `V: Alloc` can be about one type with two lifetimes, and the bound that is taken
        /// would make its lifetime that of the goal, which may be a local one.
        /// A set of constraints of its own looks at it, with a node for each lifetime and without the bounds. If
        /// nothing at all is asked of those nodes, nothing is asked of the lifetimes that the goal has.
        fn general(s: *S, tr: Def, erased: T) !bool {
            if (s.args == T.no_args) return false;
            const slot = try s.generals.getOrPut(s.a, .{ .trait = tr, .args = erased });
            if (slot.found_existing) return slot.value_ptr.*;
            slot.value_ptr.* = false;
            var apart: S = .{
                .a = s.a,
                .ts = s.ts,
                .q = s.q,
                .cache = s.cache,
                .b = s.b,
                .args = .no_args,
                .paid = null,
                .thorough = s.thorough,
                .coroutine = null,
                .guarded = s.guarded,
                .needs = null,
                .table = s.table,
                .at = s.at,
            };
            defer s.table = apart.table;
            slot.value_ptr.* = apart.unasked(tr, erased) catch |err| switch (err) {
                error.OutOfMemory, error.Reported => return err,
                else => false,
            };
            return slot.value_ptr.*;
        }

        fn unasked(s: *S, tr: Def, erased: T) !bool {
            _ = try s.node();
            _ = try s.universal();
            const args = try s.land(erased, .fresh);
            // Without an impl the proof is one of the language, and `trait` says of those only what they relate.
            if (!(try s.q.trait(tr)).flags.auto and try s.picked(tr, args) == null) return false;
            try s.trait(tr, args, 0);
            return !s.vague and
                s.hard.items.len +
                    s.returned.items.len +
                    s.due.items.len +
                    s.known.items.len +
                    s.choices.items.len +
                    s.hidden_types.count() == 0;
        }

        const Chosen = struct { def: Def, args: T };

        /// The impl for a goal, with nodes for its parameters that satisfy its header.
        fn select(s: *S, tr: Def, args: T, depth: usize) anyerror!?Chosen {
            const it = try s.picked(tr, args) orelse return null;
            const header = try s.land(try fold.subst(s.ts, (try s.q.impl(it.def)).trait.?.args, it.args), .unknown);
            try s.lists(header, args, .exact, header, args, 0);
            if (s.paid) |paid| try paid.put(s.a, .{ .def = it.def, .need = .header, .args = try s.erase(it.args) }, {});
            try s.demand(it.def, it.args, depth + 1);
            // The impl may count on lifetimes that its header implies, and only a trait above says them.
            for (try s.q.superOutlives(tr)) |p| try s.prove(try fold.subst(s.ts, p, args), depth + 1);
            return it;
        }

        /// The impl and its arguments. Nothing is owed yet.
        fn picked(s: *S, tr: Def, args: T) anyerror!?Chosen {
            const snap = s.table.snapshot();
            defer s.table.rollback(snap);
            var solver = Solver.init(s.q, &s.table, s.cache, s.erased_env);
            solver.ts = s.ts;
            const inst = solver.selection(tr, try s.erase(args), .ignored) catch |err| switch (err) {
                error.OutOfMemory, error.Reported => return err,
                // Lifetimes may decide between two impls.
                else => {
                    try s.lose(&.{args});
                    return null;
                },
            } orelse return null;
            const erased = try s.table.resolve(inst.args);
            if (s.ts.flags(erased).has_infer) {
                try s.lose(&.{args});
                return null;
            }
            return .{
                .def = inst.def,
                .args = try s.parameters(inst.def, (try s.q.impl(inst.def)).trait.?.args, args, erased, true),
            };
        }

        /// The arguments of an impl's parameters that the goal fixes, or the value of a projection in a
        /// bound: `F: Fn(A) -> R` gives `R`. New nodes that equal them say the same, but then no two
        /// proofs of one goal have the same terms, and nested futures take exponential time.
        fn parameters(s: *S, def: Def, header: T, given: T, erased: T, land_missing: bool) !T {
            const wanted = s.ts.items(erased);
            var fit: Fit = .{ .s = s, .erased = wanted, .found = try s.a.alloc(?Arg, wanted.len) };
            for (fit.found, wanted) |*slot, arg| {
                slot.* = if (try s.quiet(arg.term())) arg else null;
                fit.missing += @intFromBool(slot.* == null);
            }
            try fit.pair(header, given, 0);
            const preds = if (fit.missing == 0) &.{} else try s.q.predicates(def);
            var before = fit.missing + 1;
            while (fit.missing != 0 and fit.missing < before) {
                before = fit.missing;
                for (preds) |pred| {
                    if (s.ts.tag(pred) == .is_projection) {
                        const p = s.ts.get(pred).is_projection;
                        if (p.regions != 0 or
                            p.term.sort != .ty or
                            try fit.lacks(p.term.term()) == 0 or
                            try fit.lacks(p.args) != 0)
                        {
                            continue;
                        }
                        const known = try s.a.dupe(Arg, wanted);
                        for (known, fit.found) |*arg, slot| arg.* = slot orelse arg.*;
                        const of = try s.land(try fold.subst(s.ts, p.args, try s.ts.list(known)), .unknown);
                        try fit.pair(
                            p.term.term(),
                            try s.project(try s.ts.make(.{ .alias = .{
                                .kind = .projection,
                                .def = p.def,
                                .args = of,
                            } })),
                            0,
                        );
                    }
                }
            }
            const out = try s.a.dupe(Arg, wanted);
            for (out, fit.found) |*arg, slot| {
                arg.* = slot orelse if (land_missing) .of(arg.sort, try s.land(arg.term(), .fresh)) else arg.*;
            }
            return s.ts.list(out);
        }

        const Fit = struct {
            s: *S,
            erased: []const Arg,
            found: []?Arg,
            missing: usize = 0,

            fn index(k: ty.Kind) ?u32 {
                return switch (k) {
                    inline .param, .re_param, .ct_param => |v| v.index,
                    else => null,
                };
            }

            fn pair(w: *Fit, pattern: T, value_: T, above: usize) anyerror!void {
                const s = w.s;
                if (w.missing == 0 or
                    above >= max_depth or
                    !s.ts.flags(pattern).has_param or
                    s.ts.flags(value_).outer != 0)
                {
                    return;
                }
                const p = s.ts.get(pattern);
                if (index(p)) |i| {
                    if (w.found[i] != null or try s.erase(value_) != w.erased[i].term()) return;
                    w.found[i] = .of(w.erased[i].sort, value_);
                    w.missing -= 1;
                    return;
                }
                const k = s.ts.get(value_);
                // What a projection is made of does not follow from it.
                if (p == .alias or meta.activeTag(p) != meta.activeTag(k)) return;
                switch (p) {
                    .list, .prim => {},
                    inline else => |v| if (@hasField(@TypeOf(v), "regions") and v.regions != 0) return,
                }
                var x: Kids = .{ .a = s.a };
                var y: Kids = .{ .a = s.a };
                _ = try fold.mapChildren(s.ts, pattern, &x);
                _ = try fold.mapChildren(s.ts, value_, &y);
                if (x.list.items.len != y.list.items.len) return;
                for (x.list.items, y.list.items) |a, b| try w.pair(a, b, above + 1);
            }

            /// How many parameters in a term have no argument yet.
            fn lacks(w: *Fit, t: T) !usize {
                var names: Names = .{ .w = w };
                _ = try names.visit(t);
                return names.count;
            }

            const Names = struct {
                w: *Fit,
                count: usize = 0,

                pub fn visit(n: *Names, t: T) anyerror!T {
                    const ts = n.w.s.ts;
                    if (!ts.flags(t).has_param) return t;
                    if (index(ts.get(t))) |i| {
                        n.count += @intFromBool(n.w.found[i] == null);
                        return t;
                    }
                    return fold.mapChildren(ts, t, n);
                }
            };
            const Kids = struct {
                a: A,
                list: ArrayList(T) = .empty,

                pub fn visit(w: *Kids, t: T) anyerror!T {
                    try w.list.append(w.a, t);
                    return t;
                }
            };
        };

        /// The solver may have found an impl for what the owner's bounds say too.
        /// Whoever proved the bound proved what that impl asks.
        fn vouched(s: *S, tr: Def, erased: T) !void {
            const paid = s.paid orelse return;
            const snap = s.table.snapshot();
            defer s.table.rollback(snap);
            var solver = Solver.init(s.q, &s.table, s.cache, .no_args);
            const found = solver.selection(tr, erased, .ignored) catch |err|
                if (err == error.OutOfMemory) return err else null;
            const inst = found orelse return;
            const args = try s.table.resolve(inst.args);
            if (s.ts.flags(args).has_infer) return;
            try paid.put(s.a, .{ .def = inst.def, .need = .header, .args = args }, {});
            for (try s.q.predicates(inst.def), 0..) |pred, i| {
                if (outlives.is(s.ts, pred)) {
                    try paid.put(s.a, .{ .def = inst.def, .need = .{ .predicate = @intCast(i) }, .args = args }, {});
                }
            }
        }

        /// Everything declared on `def` and its parents, for these arguments.
        fn demand(s: *S, def: Def, args: T, depth: usize) anyerror!void {
            if (args == T.no_args and s.paid == null) return;
            // `outlives_only` leaves out goals that a later demand has to prove.
            if (!s.outlives_only and
                (try s.demanded.getOrPut(s.a, .{
                    .def = def,
                    .args = args,
                    .thorough = @intFromBool(s.thorough),
                })).found_existing)
            {
                return;
            }
            var d = def;
            for (0..64) |_| {
                for (try s.q.predicates(d), 0..) |pred, i| {
                    const goal = try fold.subst(s.ts, pred, args);
                    if (outlives.is(s.ts, pred)) {
                        if (s.paid) |paid| {
                            try paid.put(
                                s.a,
                                .{
                                    .def = d,
                                    .need = .{ .predicate = @intCast(i) },
                                    .args = try s.erase(try query.front(s.q, s.ts, d, args)),
                                },
                                {},
                            );
                        }
                    }
                    try s.prove(goal, depth);
                }
                switch (s.q.kind(d)) {
                    .struct_, .enum_, .union_ => for (try s.q.inferredOutlives(d)) |pred|
                        try s.prove(try fold.subst(s.ts, pred, args), depth),
                    else => {},
                }
                if (s.q.kind(d) == .trait) {
                    try s.prove(try s.ts.traitGoal(d, try query.front(s.q, s.ts, d, args)), depth);
                }
                if (s.q.kind(d) == .impl and (try s.q.impl(d)).trait == null) {
                    // The signature names the header's own lifetimes through `Self`.
                    if (s.paid) |paid| {
                        try paid.put(
                            s.a,
                            .{ .def = d, .need = .header, .args = try s.erase(try query.front(s.q, s.ts, d, args)) },
                            {},
                        );
                    }
                    // `S::new` names `S`, and the impl need not repeat what `S` asks.
                    try s.formed(try s.land(try fold.subst(s.ts, (try s.q.impl(d)).self, args), .unknown), depth);
                }
                d = s.q.parent(d) orelse return;
                switch (s.q.kind(d)) {
                    .fn_, .assoc_fn, .impl, .trait, .struct_, .enum_, .union_, .variant, .closure => {},
                    else => return,
                }
            }
            return error.GapRegionParentDepth;
        }

        fn pay(s: *S, goal: T) !void {
            const paid = s.paid orelse return;
            try paid.put(
                s.a,
                .{ .def = .none, .need = .{ .goal = try outlives.key(s.ts, try s.erase(goal)) }, .args = .no_args },
                {},
            );
        }

        /// The bounds that the result of a call of `def` needs, among the opened types of its signature.
        fn form(s: *S, def: Def, args: T, needs: []const outlives.Bound, opened: []const Arg, use: Use) !void {
            for (needs, 0..) |n, i| {
                if (use == .called or s.ts.flags(n.subject).outer == 0 and s.ts.flags(n.bound).outer == 0) {
                    try s.outlive(
                        try s.land(opened[2 * i].term(), .unknown),
                        try s.free(try s.land(opened[2 * i + 1].term(), .unknown)),
                        0,
                    );
                }
            }
            try s.paid.?.put(s.a, .{ .def = def, .need = .result, .args = try s.erase(args) }, {});
        }

        fn prove(s: *S, pred: T, depth: usize) anyerror!void {
            if (s.outlives_only and !outlives.is(s.ts, pred)) return;
            if ((try s.goals.getOrPut(s.a, .{ .pred = pred, .thorough = @intFromBool(s.thorough) })).found_existing) {
                return;
            }
            try s.pay(pred);
            const f = s.ts.flags(pred);
            if (!s.thorough and !f.has_infer and !f.has_param and !f.has_region and try s.quiet(pred)) return;
            try s.spend();
            const goal = try s.instantiate(pred, .every);
            switch (s.ts.get(goal)) {
                .outlives_region => |p| try s.edge(try s.free(p.a), try s.free(p.b)),
                .outlives_ty => |p| try s.outlive(try s.land(p.ty, .unknown), try s.free(p.region), 0),
                .is_projection => |p| {
                    const args = try s.land(p.args, .unknown);
                    const wanted = try s.land(p.term.term(), .unknown);
                    try s.pay(try s.ts.make(.{ .is_projection = .{
                        .regions = 0,
                        .def = p.def,
                        .args = args,
                        .term = .of(p.term.sort, wanted),
                    } }));
                    if (p.term.sort != .ty) return;
                    const got = try s.project(try s.ts.make(.{ .alias = .{
                        .kind = .projection,
                        .def = p.def,
                        .args = args,
                    } }));
                    try s.equate(got, wanted);
                    // Whoever has the item has the trait, for the same lifetimes.
                    const asked = s.ts.get(pred).is_projection;
                    const tr = s.q.parent(p.def) orelse return error.MissingProjectionParent;
                    try s.pay(try s.ts.make(.{ .is_trait = .{
                        .trait = tr,
                        .args = try query.front(s.q, s.ts, tr, asked.args),
                        .regions = asked.regions,
                        .constness = .not,
                        .polarity = .positive,
                    } }));
                },
                .is_trait => |p| if (p.polarity == .positive) {
                    const args = try s.land(p.args, .unknown);
                    try s.pay(try s.ts.traitGoal(p.trait, args));
                    try s.trait(p.trait, args, depth);
                },
                .each_field => |p| {
                    const members = @import("../../types/members.zig");
                    const args = try s.land(p.args, .unknown);
                    const container = s.ts.items(args)[0].term();
                    if (s.ts.flags(container).has_param) {
                        switch (try s.find(s.env, .each_field, p.trait, try s.erase(args))) {
                            .one => |fact| return s.equate(s.ts.get(fact).each_field.args, args),
                            .nothing, .several => {},
                        }
                    }
                    const fields = try members.Members.ofContainer(s.ts, s.q, container, false) orelse
                        return s.lose(&.{args});
                    for (0..fields.count(s.ts)) |i| {
                        const field_type = try fields.fieldTypeWithRegions(s.ts, s.q, @intCast(i), .keep);
                        try s.prove(
                            try members.instance(s.ts, .{ .trait = p.trait, .args = args }, field_type),
                            depth + 1,
                        );
                    }
                },
                .const_has_type, .const_holds => {},
                else => return error.GapRegionPredicate,
            }
        }

        fn trait(s: *S, tr: Def, args: T, depth: usize) anyerror!void {
            if (depth >= max_depth) return error.GapRegionDepth;
            const items = s.ts.items(args);
            const self = items[0].term();
            const lang = s.q.langOf(tr);
            if (lang != null and lang.? == .sized) return s.sized(self, 0);
            if (outlives.indifferent(lang)) return;
            const erased = try s.erase(args);
            const written = try s.find(s.env, .is_trait, tr, erased);
            if (written != .nothing and try s.general(tr, erased)) return s.vouched(tr, erased);
            switch (written) {
                .one => |p| {
                    try s.equate(s.ts.get(p).is_trait.args, args);
                    return s.vouched(tr, erased);
                },
                .several => return s.lose(&.{args}),
                .nothing => {},
            }
            if (s.q.kind(tr) == .trait_alias) return s.demand(tr, args, depth + 1);
            if ((try s.q.trait(tr)).flags.auto) {
                const proved = try s.auto().holds(tr, try s.eraseVague(self), 0);
                // What a trait declares of its item can prove this without an impl, but the solver may have
                // gone through one, and what that impl asks is owed.
                if (!proved or s.thorough) try s.conducted(tr, args, depth, proved);
                return;
            }
            if (lang) |item| switch (item) {
                .@"fn", .fn_mut, .fn_once, .async_fn, .async_fn_mut, .async_fn_once => if (try s.callable(
                    self,
                    .proven,
                    if (item == .fn_once or item == .async_fn_once) .given else .some,
                    depth + 1,
                )) |sig| return s.pass(items[1].term(), sig, .proven),
                .unsize, .coerce_unsized, .dispatch_from_dyn => if (items.len == 2)
                    return s.unsize(self, items[1].term(), depth + 1),
                // Erasing the source type must not extend the lifetime of the object recovered from it.
                .try_as_dyn => if (s.ts.tag(self) == .dynamic) {
                    if (items.len != 2 or items[1].sort != .region) return error.InvalidTraitArguments;
                    return s.equate(s.ts.get(self).dynamic.region, items[1].term());
                },
                else => {},
            };
            switch (s.ts.get(self)) {
                .alias, .dynamic => switch (try s.find(try s.own(self), .is_trait, tr, erased)) {
                    .one => |p| {
                        try s.equate(s.ts.get(p).is_trait.args, args);
                        // An object is an implementor too: it owes what `trait P: B` and `type I: B` ask of one.
                        if (s.ts.tag(self) == .dynamic) {
                            for (try s.q.superPredicates(tr)) |sup| switch (s.ts.tag(sup)) {
                                .outlives_ty, .is_trait => try s.prove(try fold.subst(s.ts, sup, args), depth + 1),
                                else => {},
                            };
                            for (s.ts.items(s.ts.get(self).dynamic.preds)) |entry| {
                                if (s.ts.tag(entry.term()) != .exists_projection) continue;
                                const item = s.ts.get(entry.term()).exists_projection.def;
                                if (s.q.parent(item) != tr) continue;
                                for (try s.q.itemBounds(item)) |bound| switch (s.ts.tag(bound)) {
                                    .outlives_ty, .is_trait, .is_projection => try s.prove(
                                        try fold.subst(s.ts, bound, args),
                                        depth + 1,
                                    ),
                                    else => {},
                                };
                            }
                        }
                        return;
                    },
                    .several => return s.lose(&.{args}),
                    .nothing => {},
                },
                else => {},
            }
            if (try s.select(tr, args, depth) != null) return;
            if (lang) |item| if (item == .copy or item == .clone) return s.parts(tr, self, depth + 1);
            // A proof that is no impl can only fix the trait's own arguments.
            for (items[1..]) |arg| if ((try s.all(arg.term())).len != 0) return s.lose(&.{args});
        }

        /// A projection declared `?Sized` can have a size for some lifetimes only.
        fn sized(s: *S, t: T, depth: usize) anyerror!void {
            // The last field of a type without a projection can have one, by an impl that answers for a debt.
            if (!s.thorough and (!s.ts.flags(t).has_alias or try s.quiet(t))) return;
            if (depth >= max_depth) return s.lose(&.{t});
            switch (s.ts.get(t)) {
                .alias => {
                    const tr = s.q.lang(.sized) orelse return;
                    const args = try s.ts.list(&.{.of(.ty, t)});
                    const erased = try s.erase(args);
                    if (try s.find(try s.own(t), .is_trait, tr, erased) != .nothing) return;
                    switch (try s.find(s.env, .is_trait, tr, erased)) {
                        .one => |p| try s.equate(s.ts.get(p).is_trait.args, args),
                        .several => try s.lose(&.{args}),
                        .nothing => {},
                    }
                },
                .tuple => |v| {
                    const elems = s.ts.items(v.elems);
                    if (elems.len != 0) try s.sized(elems[elems.len - 1].term(), depth + 1);
                },
                .adt => |v| {
                    const info = try s.q.adt(v.def);
                    if (info.kind != .struct_ or info.variants[0].fields.len == 0) return;
                    try s.sized(try s.field(t, 0, @intCast(info.variants[0].fields.len - 1), null), depth + 1);
                },
                else => {},
            }
        }

        /// The language proves these part by part.
        fn parts(s: *S, tr: Def, t: T, depth: usize) !void {
            const list = switch (s.ts.get(t)) {
                .tuple => |v| v.elems,
                .array => |v| try s.ts.list(&.{.of(.ty, v.elem)}),
                .pattern => |v| try s.ts.list(&.{.of(.ty, v.ty)}),
                .closure, .coroutine_closure => try s.captured(t),
                else => return,
            };
            for (s.ts.items(list)) |arg| {
                const goal = try s.ts.traitGoal(tr, try s.ts.list(&.{arg}));
                try s.prove(goal, depth);
            }
        }

        fn auto(s: *S) @import("auto.zig").Auto(Q) {
            return .{
                .a = s.a,
                .ts = s.ts,
                .q = s.q,
                .table = &s.table,
                .cache = s.cache,
                .env = s.erased_env,
                .known = &s.autos,
                .budget = &s.budget,
            };
        }

        /// An auto trait that rests on which lifetimes the type has: an impl whose header says that
        /// two of them are one, say. Every proof below that needs no lifetime ends at its own type.
        /// `proved`: only what the impls on the way ask is wanted.
        fn conducted(s: *S, tr: Def, args: T, depth: usize, proved: bool) anyerror!void {
            const self = s.ts.items(args)[0].term();
            if (s.ts.tag(self) == .alias) {
                const alias = s.ts.get(self).alias;
                if (alias.kind != .opaque_) {
                    if (!proved) {
                        if ((try s.all(args)).len == 0) return error.GapOutlives;
                        return s.lose(&.{args});
                    }
                    return;
                }
                if (proved and s.paid == null) return;
                // A stated bound is checked by the maker. Otherwise the solver can
                // have reached an impl through the value hidden behind `impl Trait`.
                if (proved and try s.find(try s.own(self), .is_trait, tr, try s.erase(args)) != .nothing) return;
                const owner = query.definer(s.q, alias.def) orelse return if (proved) {} else error.GapOutlives;
                if (query.defines(s.q, s.b.owner, alias.def)) return if (proved) {} else error.GapOutlives;
                const given = try query.front(s.q, s.ts, alias.def, alias.args);
                const concrete = try s.revealedOpaque(owner, alias.def, given) orelse
                    return if (proved) {} else error.GapOutlives;
                if (s.ts.tag(concrete) == .coroutine) return s.heldAuto(tr, concrete, 0, depth + 1, proved);
                if (proved) return s.proveHiddenAuto(tr, concrete, depth + 1);
                if (!try s.hasErased(concrete)) {
                    return s.prove(try s.ts.traitGoal(tr, try s.ts.list(&.{.of(.ty, concrete)})), depth + 1);
                }
                return error.GapOutlives;
            }
            if (try s.select(tr, args, depth) != null) return;
            switch (s.ts.get(self)) {
                .adt => |v| {
                    const info = try s.q.adt(v.def);
                    if (info.flags.phantom_data) return s.each(tr, v.args, depth);
                    for (info.variants) |variant| for (variant.fields) |f|
                        try s.each(
                            tr,
                            try s.ts.list(&.{.of(
                                .ty,
                                try s.land(try fold.subst(s.ts, try s.q.typeOf(f), v.args), .unknown),
                            )}),
                            depth,
                        );
                },
                .coroutine => {
                    const captures = try s.captured(self);
                    try s.each(tr, captures, depth);
                    try s.heldAuto(tr, self, s.ts.items(captures).len, depth + 1, proved);
                },
                .closure, .coroutine_closure => try s.each(tr, try s.captured(self), depth),
                .tuple => |v| try s.each(tr, v.elems, depth),
                inline .slice, .array => |v| try s.each(tr, try s.ts.list(&.{.of(.ty, v.elem)}), depth),
                inline .pattern, .ref, .ptr => |v| try s.each(tr, try s.ts.list(&.{.of(.ty, v.ty)}), depth),
                else => if (!proved) try s.lose(&.{args}),
            }
        }

        /// The hidden type behind `def`, including a trait method's opaque selected for `given`.
        fn revealedOpaque(s: *S, owner: Def, def: Def, given: T) !?T {
            assert(s.q.kind(def) == .opaque_type);
            assert(query.definer(s.q, def) == owner);
            if (s.q.parent(owner)) |p| {
                if (s.q.kind(p) == .trait) return try s.traitHidden(p, owner, def, given);
            }
            return try fold.subst(s.ts, try s.q.revealed(def), given);
        }

        /// Resolve a trait method's opaque type while preserving caller regions through the selected provider.
        fn traitHidden(s: *S, tr: Def, owner: Def, def: Def, given: T) !?T {
            const hidden_mod = @import("../../types/hidden.zig");
            const owner_args = try query.front(s.q, s.ts, owner, given);
            const from: solve.Instance = blk: {
                const snap = s.table.snapshot();
                defer s.table.rollback(snap);
                var solver = Solver.init(s.q, &s.table, s.cache, s.erased_env);
                solver.ts = s.ts;
                const found = solver.provider(owner, try s.erase(owner_args)) catch |err| switch (err) {
                    error.AmbiguousImpl => return null,
                    else => return err,
                } orelse return null;
                const resolved = try s.table.resolve(found.args);
                if (s.ts.flags(resolved).has_infer) return null;
                break :blk .{ .def = found.def, .args = resolved };
            };
            if (from.def == owner) return try fold.subst(s.ts, try s.q.revealed(def), given);
            const impl_def = s.q.parent(from.def) orelse return error.MissingImplParent;
            assert(s.q.kind(impl_def) == .impl);
            const trait_given = try query.front(s.q, s.ts, tr, owner_args);
            const impl_erased = try query.front(s.q, s.ts, impl_def, from.args);
            const impl_args = try s.parameters(
                impl_def,
                (try s.q.impl(impl_def)).trait.?.args,
                trait_given,
                impl_erased,
                false,
            );
            const method_args = try solve.concat(
                s.ts,
                s.ts.items(impl_args),
                s.ts.items(owner_args)[s.ts.items(trait_given).len..],
            );
            const returned = try s.implReturn(owner, def, given, owner_args, from.def, method_args);
            var opaques: ArrayList(OpaqueEntry) = .empty;
            defer opaques.deinit(s.a);
            const owner_tys = s.ts.items(s.ts.field((try s.q.signature(owner)).sig, .sig, .tys));
            try s.pairOpaque(owner, owner_tys[owner_tys.len - 1].term(), returned, &opaques, 0, 0);
            if (try s.behindOpaque(owner, def, given, &opaques)) |found| return found;
            const snap = s.table.snapshot();
            defer s.table.rollback(snap);
            var solver = Solver.init(s.q, &s.table, s.cache, s.erased_env);
            solver.ts = s.ts;
            const found = hidden_mod.find(&solver, owner, def, try s.erase(given)) catch |err| switch (err) {
                error.AmbiguousImpl => return null,
                else => return err,
            };
            const resolved = try s.table.resolve(found orelse return null);
            return if (s.ts.flags(resolved).has_infer) null else resolved;
        }

        const OpaqueEntry = struct { def: Def, hidden: T, value: T, level: usize };

        /// Pair a trait method's declared return structure against the impl's return type, normalizing projections.
        fn pairOpaque(
            s: *S,
            owner: Def,
            shape: T,
            value_: T,
            found: *ArrayList(OpaqueEntry),
            level: usize,
            nest: usize,
        ) anyerror!void {
            if (nest >= max_depth) return error.GapRegionDepth;
            if (!s.ts.flags(shape).has_alias) return;
            const val = try s.projectTop(value_);
            if (s.ts.tag(shape) == .alias) {
                const a = s.ts.get(shape).alias;
                if (a.kind == .opaque_ and query.definer(s.q, a.def) == owner) {
                    try found.append(s.a, .{ .def = a.def, .hidden = shape, .value = val, .level = level });
                }
                return;
            }
            if (s.ts.tag(shape) != s.ts.tag(val)) return error.InvalidHiddenType;
            var x: Fit.Kids = .{ .a = s.a };
            var y: Fit.Kids = .{ .a = s.a };
            _ = try fold.mapChildren(s.ts, shape, &x);
            _ = try fold.mapChildren(s.ts, val, &y);
            if (x.list.items.len != y.list.items.len) return error.InvalidHiddenType;
            for (x.list.items, y.list.items) |a_, b_| try s.pairOpaque(owner, a_, b_, found, level, nest + 1);
        }

        /// Follow associated-type bounds of outer opaques (`impl It<V = impl Az>`) while preserving caller regions.
        fn behindOpaque(s: *S, owner: Def, def: Def, given: T, found: *ArrayList(OpaqueEntry)) !?T {
            var idx: usize = 0;
            while (idx < found.items.len) : (idx += 1) {
                try s.spend();
                const x = found.items[idx];
                if (x.def == def) return x.value;
                if (x.level >= max_depth) return error.GapRegionDepth;
                const x_arity = try query.arity(s.q, s.ts, x.def);
                const x_args = if (s.ts.items(given).len >= x_arity) given else blk: {
                    const padded = try s.a.alloc(Arg, x_arity);
                    const src = s.ts.items(given);
                    @memcpy(padded[0..src.len], src);
                    @memset(padded[src.len..], .of(.region, .re_erased));
                    break :blk try s.ts.list(padded);
                };
                const x_erased = try fold.erase(s.ts, try s.erase(try fold.subst(s.ts, x.hidden, x_args)));
                for (try s.q.itemBounds(x.def)) |raw| {
                    if (s.ts.tag(raw) != .is_projection) continue;
                    const p = s.ts.get(raw).is_projection;
                    if (p.regions != 0 or p.term.sort != .ty or !s.ts.flags(p.term.term()).has_alias) continue;
                    const named = try s.ts.make(.{ .alias = .{ .kind = .projection, .def = p.def, .args = p.args } });
                    var replace_opaque: ReplaceOpaque = .{ .s = s, .def = x.def, .erased = x_erased, .value = x.value };
                    const known = try replace_opaque.visit(try fold.subst(s.ts, named, x_args));
                    try s.pairOpaque(owner, p.term.term(), known, found, x.level + 1, 0);
                }
            }
            return null;
        }

        const ReplaceOpaque = struct {
            s: *S,
            def: Def,
            erased: T,
            value: T,
            depth: usize = 0,

            pub fn visit(r: *ReplaceOpaque, t: T) anyerror!T {
                if (r.depth >= max_depth) return error.GapRegionDepth;
                const ts = r.s.ts;
                if (!ts.flags(t).has_alias) return t;
                if (ts.tag(t) == .alias) {
                    const a = ts.get(t).alias;
                    if (a.kind == .opaque_ and a.def == r.def and try fold.erase(ts, try r.s.erase(t)) == r.erased) {
                        return r.value;
                    }
                }
                r.depth += 1;
                defer r.depth -= 1;
                return fold.mapChildren(ts, t, r);
            }
        };

        /// The impl method's return type instantiated with caller early-bound and late-bound regions.
        fn implReturn(s: *S, owner: Def, def: Def, given: T, owner_args: T, impl_fn: Def, method_args: T) !T {
            const impl_sig = try s.q.signature(impl_fn);
            const impl_subst = try fold.subst(s.ts, impl_sig.sig, method_args);
            const impl_tys = s.ts.items(s.ts.field(impl_subst, .sig, .tys));
            const impl_out = impl_tys[impl_tys.len - 1].term();
            if (impl_sig.regions == 0) return s.projectTop(impl_out);

            const owner_sig = try s.q.signature(owner);
            const owner_late = try s.a.alloc(Arg, owner_sig.regions);
            @memset(owner_late, .of(.region, .re_erased));
            const declared_args = s.ts.items(s.ts.field(try s.q.typeOf(def), .alias, .args));
            const given_args = s.ts.items(given);
            for (declared_args, 0..) |arg, i| {
                if (i < given_args.len and arg.sort == .region and s.ts.tag(arg.term()) == .re_bound) {
                    const b = s.ts.get(arg.term()).re_bound;
                    if (b.depth == 0 and b.index < owner_late.len) owner_late[b.index] = given_args[i];
                }
            }
            var owner_subst = try fold.subst(s.ts, owner_sig.sig, owner_args);
            if (owner_sig.regions != 0) owner_subst = try fold.open(s.ts, owner_subst, try s.ts.list(owner_late));
            const owner_tys = s.ts.items(s.ts.field(owner_subst, .sig, .tys));

            const impl_late = try s.a.alloc(Arg, impl_sig.regions);
            @memset(impl_late, .of(.region, .re_erased));
            var late_bind: BindLate = .{
                .s = s,
                .found = try s.a.alloc(?T, impl_sig.regions),
                .conflict = try s.a.alloc(bool, impl_sig.regions),
            };
            @memset(late_bind.found, null);
            @memset(late_bind.conflict, false);
            if (impl_tys.len == owner_tys.len) {
                for (impl_tys[0 .. impl_tys.len - 1], owner_tys[0 .. owner_tys.len - 1]) |p, v| {
                    try late_bind.pair(p.term(), try s.projectTop(v.term()), 0);
                }
            }
            for (impl_late, late_bind.found, late_bind.conflict) |*slot, found, bad| {
                if (!bad) {
                    if (found) |r| {
                        slot.* = .of(.region, r);
                    }
                }
            }
            return s.projectTop(try fold.open(s.ts, impl_out, try s.ts.list(impl_late)));
        }

        fn projectTop(s: *S, t: T) !T {
            var cur = t;
            var steps: usize = 0;
            while (s.ts.tag(cur) == .alias and s.ts.get(cur).alias.kind == .projection) : (steps += 1) {
                if (steps >= max_depth) return error.GapRegionDepth;
                const next = try s.project(cur);
                if (next == cur) break;
                cur = next;
            }
            return cur;
        }

        /// Match an impl method's input types against the trait method's opened inputs to map late-bound regions.
        const BindLate = struct {
            s: *S,
            found: []?T,
            conflict: []bool,

            fn pair(w: *BindLate, pattern: T, value_: T, above: usize) anyerror!void {
                const s = w.s;
                if (above >= max_depth) return error.GapRegionDepth;
                if (s.ts.flags(pattern).outer == 0 or s.ts.flags(value_).outer != 0) return;
                const p = s.ts.get(pattern);
                if (p == .re_bound) {
                    if (p.re_bound.depth == 0 and p.re_bound.index < w.found.len and ty.isRegion(s.ts.tag(value_))) {
                        const idx = p.re_bound.index;
                        if (w.found[idx]) |prev| {
                            if (prev != value_) w.conflict[idx] = true;
                        } else {
                            w.found[idx] = value_;
                        }
                    }
                    return;
                }
                const k = s.ts.get(value_);
                if (p == .alias or meta.activeTag(p) != meta.activeTag(k)) return;
                switch (p) {
                    .adt => |v| if (v.def != k.adt.def) return,
                    .list, .prim => {},
                    inline else => |v| if (@hasField(@TypeOf(v), "regions") and v.regions != 0) return,
                }
                var x: Fit.Kids = .{ .a = s.a };
                var y: Fit.Kids = .{ .a = s.a };
                _ = try fold.mapChildren(s.ts, pattern, &x);
                _ = try fold.mapChildren(s.ts, value_, &y);
                if (x.list.items.len != y.list.items.len) return;
                for (x.list.items, y.list.items) |a_, b_| try w.pair(a_, b_, above + 1);
            }
        };

        /// Pay impl debts under a hidden or held type already proved lifetime-independent by `auto.holds`.
        /// Deduplicate on the un-landed goal so repeated futures do not re-allocate fresh nodes.
        fn proveHiddenAuto(s: *S, tr: Def, raw: T, depth: usize) anyerror!void {
            const key = try s.ts.traitGoal(tr, try s.ts.list(&.{.of(.ty, raw)}));
            const entry: Goal = .{ .pred = key, .thorough = @intFromBool(s.thorough) };
            if (s.goals.contains(entry)) return;
            const landed = try s.land(raw, .fresh);
            if (landed != raw) try s.goals.put(s.a, entry, {});
            try s.prove(try s.ts.traitGoal(tr, try s.ts.list(&.{.of(.ty, landed)})), depth);
        }

        /// Whether `t` contains an erased region or an un-landed closure/coroutine with inaccessible lifetimes.
        fn hasErased(s: *S, t: T) !bool {
            var w: ErasedWalk = .{ .s = s };
            _ = try w.visit(t);
            return w.found;
        }

        const ErasedWalk = struct {
            s: *S,
            found: bool = false,
            depth: u32 = 0,

            pub fn visit(w: *ErasedWalk, t: T) anyerror!T {
                const s = w.s;
                if (w.found) return t;
                const f = s.ts.flags(t);
                if (!f.has_region and !f.has_hidden) return t;
                if (w.depth >= max_depth) return error.GapRegionDepth;
                w.depth += 1;
                defer w.depth -= 1;
                const k = s.ts.get(t);
                if (k == .re_erased or (hides(k) and try s.hidden(k) == null)) {
                    w.found = true;
                    return t;
                }
                return fold.mapChildren(s.ts, t, w);
            }
        };

        // A caller cannot choose lifetimes for a suspended local. A type without
        // erased internal lifetimes can be proved directly with the caller's region nodes.
        // When a local mixes caller lifetimes with erased internal borrows (such as `(a, &n)`),
        // `eraseVague` keeps `'static` for `auto.holds` and structural containers are decomposed
        // component-by-component so caller lifetimes still produce normal lifetime constraints.
        fn heldAuto(s: *S, tr: Def, task: T, skip: usize, depth: usize, proved: bool) anyerror!void {
            assert(s.ts.tag(task) == .coroutine);
            if (depth >= max_depth) return error.GapRegionDepth;
            try s.spend();
            const v = s.ts.get(task).coroutine;
            const list = try fold.subst(s.ts, try s.q.held(v.def), v.args);
            assert(skip <= s.ts.items(list).len);
            for (s.ts.items(list)[skip..]) |arg| {
                try s.heldAutoTerm(tr, arg.term(), depth, proved);
            }
        }

        fn heldAutoTerm(s: *S, tr: Def, t: T, depth: usize, proved: bool) anyerror!void {
            const pred = try s.ts.traitGoal(tr, try s.ts.list(&.{.of(.ty, t)}));
            const mode: u32 = @bitCast(HeldMode{ .proved = proved, .thorough = s.thorough });
            if ((try s.held_autos.getOrPut(s.a, .{ .pred = pred, .mode = mode })).found_existing) return;
            if (depth >= max_depth) return error.GapRegionDepth;
            try s.spend();
            if (!try s.hasErased(t)) {
                return s.prove(pred, depth);
            }
            if (proved or try s.auto().holds(tr, try s.eraseVague(t), 0)) {
                if (s.thorough) try s.proveHiddenAuto(tr, t, depth);
                return;
            }
            const erased = try s.ts.list(&.{.of(.ty, try s.erase(t))});
            if (try s.auto().envShadows(try s.ts.traitGoal(tr, erased))) return error.GapOutlives;
            if (try s.hasAutoImpl(tr, t)) {
                return if (s.paid != null and try s.autoRefuted(tr, t)) {} else error.GapOutlives;
            }
            switch (s.ts.get(t)) {
                .tuple => |v| for (s.ts.items(v.elems)) |elem| {
                    try s.heldAutoTerm(tr, elem.term(), depth + 1, false);
                },
                inline .slice, .array => |v| try s.heldAutoTerm(tr, v.elem, depth + 1, false),
                .adt => |v| {
                    const info = try s.q.adt(v.def);
                    if (info.flags.phantom_data) {
                        for (s.ts.items(v.args)) |arg| {
                            if (arg.sort == .ty) try s.heldAutoTerm(tr, arg.term(), depth + 1, false);
                        }
                        return;
                    }
                    for (info.variants) |variant| {
                        for (variant.fields) |f| {
                            try s.heldAutoTerm(tr, try fold.subst(s.ts, try s.q.typeOf(f), v.args), depth + 1, false);
                        }
                    }
                },
                else => return if (s.paid != null and try s.autoRefuted(tr, t)) {} else error.GapOutlives,
            }
        }

        /// Whether `tr` is already refuted for `t` with erased lifetimes (so `sends` will report E0277).
        fn autoRefuted(s: *S, tr: Def, t: T) !bool {
            const snap = s.table.snapshot();
            defer s.table.rollback(snap);
            var solver = Solver.init(s.q, &s.table, s.cache, s.erased_env);
            solver.ts = s.ts;
            const goal = try s.ts.traitGoal(tr, try s.ts.list(&.{.of(.ty, try s.erase(t))}));
            return (try solver.prove(goal)).status == .no;
        }

        /// Whether `tr` has any matching or ambiguous explicit impl for `t`.
        fn hasAutoImpl(s: *S, tr: Def, t: T) !bool {
            const snap = s.table.snapshot();
            defer s.table.rollback(snap);
            var solver = Solver.init(s.q, &s.table, s.cache, s.erased_env);
            solver.ts = s.ts;
            const args = try s.ts.list(&.{.of(.ty, try s.erase(t))});
            const inst = solver.selection(tr, args, .ignored) catch |err| switch (err) {
                error.OutOfMemory, error.Reported => return err,
                else => return true,
            };
            return inst != null;
        }

        fn each(s: *S, tr: Def, list: T, depth: usize) !void {
            for (s.ts.items(list)) |arg| {
                if (arg.sort == .ty) try s.prove(try s.ts.traitGoal(tr, try s.ts.list(&.{arg})), depth + 1);
            }
        }

        /// The value of a projection, or itself when nothing more is known.
        fn project(s: *S, t: T) anyerror!T {
            if (s.projections.get(t)) |known| return known;
            try s.spend();
            // The impl can take the value from this projection again, through `where F: FnMut(A) -> R`
            // and a bound that says `R` is the projection. It stands for itself, and each round gives
            // it new lifetimes: the ones that it came with are what the body says.
            const bare = try s.erase(t);
            if ((try s.sought.getOrPut(s.a, bare)).found_existing) {
                s.interim += 1;
                return t;
            }
            defer _ = s.sought.remove(bare);
            const interim = s.interim;
            const found = try s.value(t);
            const out = if (found != t and try s.erase(found) == bare) t else found;
            // Nothing else is sought, so only this one stood for itself.
            if (s.sought.count() == 1) s.interim = interim;
            if (s.interim == interim) try s.projections.put(s.a, t, out);
            const alias = s.ts.get(t).alias;
            // Types keep it as itself where a bound such as `Self: Sub` hides the impl. All that they
            // compared with it is compared here as `out`, with its lifetimes.
            if (alias.kind == .projection) for ([_]T{ out, t }) |it|
                try s.pay(try s.ts.make(.{ .is_projection = .{
                    .regions = 0,
                    .def = alias.def,
                    .args = alias.args,
                    .term = .of(.ty, it),
                } }));
            return out;
        }

        fn value(s: *S, t: T) anyerror!T {
            const alias = s.ts.get(t).alias;
            const args = alias.args;
            switch (alias.kind) {
                .free => return s.land(try fold.subst(s.ts, try s.q.typeOf(alias.def), args), .unknown),
                .projection => {},
                .opaque_, .inherent => return t,
            }
            const items = s.ts.items(args);
            const erased = try s.erase(args);
            const self = items[0].term();
            const tr = s.q.parent(alias.def) orelse return error.MissingProjectionParent;
            const header = try query.front(s.q, s.ts, tr, alias.args);
            for (0..2) |i| {
                switch (try s.find(
                    if (i == 0) s.env else if (hasOwn(s.ts.get(self))) try s.own(self) else &.{},
                    .is_projection,
                    alias.def,
                    erased,
                )) {
                    .one => |p| {
                        const row = s.ts.get(p).is_projection;
                        try s.equate(row.args, args);
                        return row.term.term();
                    },
                    .several => |how| if (i != 0 or !try s.general(tr, try s.erase(header)))
                        return s.joined(if (i == 0) s.env else try s.own(self), alias.def, args, erased, how),
                    .nothing => {},
                }
            }
            const count = s.ts.items(header).len;
            if (s.q.langOf(tr)) |item| switch (item) {
                .fn_once, .async_fn_once, .async_fn_mut => {
                    // `CallRefFuture<'a>` says how long the closure is borrowed.
                    const last = items[items.len - 1];
                    if (try s.callable(
                        self,
                        .proven,
                        if (items.len > count and last.sort == .region)
                            .{ .during = try s.free(last.term()) }
                        else if (item == .async_fn_mut)
                            .some
                        else
                            .given,
                        0,
                    )) |sig| {
                        try s.pass(items[1].term(), sig, .proven);
                        if (s.q.langOf(alias.def) != .async_fn_once_output) return sig.output;
                        const output = s.q.lang(.future_output) orelse return error.MissingFutureOutput;
                        return sig.awaited orelse
                            s.project(try s.ts.make(.{ .alias = .{
                                .kind = .projection,
                                .def = output,
                                .args = try s.ts.list(&.{.of(.ty, sig.output)}),
                            } }));
                    }
                },
                else => {},
            };
            if (s.ts.tag(self) == .coroutine) {
                if (s.q.langOf(tr)) |item| switch (item) {
                    .future_trait, .iterator, .async_iterator, .coroutine => {
                        const returned = item == .future_trait or s.q.langOf(alias.def) == .coroutine_return;
                        return s.ts.items(try s.land(
                            try s.signed(self, .no_args),
                            .fresh,
                        ))[@intFromBool(!returned)].term();
                    },
                    else => {},
                };
            }
            // A bound hides every impl, as it does in the solver's `rigid`: the projection is a type of its own.
            const bare = s.ts.flags(try s.erase(header));
            if (bare.has_param or bare.has_alias) {
                for (0..2) |i| {
                    switch (try s.find(
                        if (i == 0) s.env else if (s.ts.tag(self) == .alias) try s.own(self) else &.{},
                        .is_trait,
                        tr,
                        try s.erase(header),
                    )) {
                        .one => |p| {
                            try s.equate(s.ts.get(p).is_trait.args, header);
                            return t;
                        },
                        .several, .nothing => {},
                    }
                }
            }
            // An item that the impl leaves out is found below.
            if (try s.select(tr, header, 0)) |inst| {
                if ((try s.q.impl(inst.def)).provides(s.q, alias.def)) |item| {
                    const with = try solve.concat(s.ts, s.ts.items(inst.args), items[count..]);
                    // `type I<'a> = () where Self: 'a`: the value does not show what the item asks of its own
                    // arguments.
                    if (items.len > count) try s.bounded(item, with);
                    return s.land(try fold.subst(s.ts, try s.q.typeOf(item), with), .unknown);
                }
            }
            const before = try s.erase(t);
            var after = before;
            const snap = s.table.snapshot();
            defer s.table.rollback(snap);
            var solver = Solver.init(s.q, &s.table, s.cache, s.erased_env);
            const r = solver.normalize(&after) catch |err| if (err == error.OutOfMemory) return err else return t;
            if (r.status != .yes or after == before or s.ts.flags(after).has_infer) return t;
            const out = try s.land(after, .fresh);
            // The metadata of a thin pointer is `()`, whatever the lifetimes in its pointee.
            if ((try s.all(out)).len == 0) return out;
            // The language's own answer relates nothing but these.
            const mixed = try s.node();
            for ([_]T{ out, args }) |x| try s.tie(x, mixed);
            return out;
        }

        /// What `def` itself asks of its arguments' lifetimes.
        fn bounded(s: *S, def: Def, args: T) !void {
            for (try s.q.predicates(def), 0..) |pred, i| {
                if (outlives.is(s.ts, pred)) {
                    if (s.paid) |paid| {
                        try paid.put(
                            s.a,
                            .{ .def = def, .need = .{ .predicate = @intCast(i) }, .args = try s.erase(args) },
                            {},
                        );
                    }
                    try s.prove(try fold.subst(s.ts, pred, args), 0);
                }
            }
        }

        fn hasOwn(k: ty.Kind) bool {
            return k == .alias or k == .dynamic;
        }

        // Calls.

        /// A call owes that every type in the signature is well formed. A bound owes nothing about
        /// the types that name its binder.
        const Use = enum { called, proven };
        /// How long a call borrows what it calls. `given`: the call owns it.
        const Lent = union(enum) { during: Node, some, given };

        /// How a value of this type is called, with new nodes for its binder.
        fn callable(s: *S, t: T, use: Use, lent: Lent, depth: usize) anyerror!?Sig {
            var hides_all = false;
            const terms = switch (s.ts.get(t)) {
                .fn_ptr => |v| s.ts.get(try s.unbind(v.sig, v.regions, .fresh)).sig.tys,
                .fn_def => |v| blk: {
                    try s.demand(v.def, v.args, depth);
                    const sig = try s.q.signature(v.def);
                    if (use == .proven) {
                        try s.formed(
                            try s.land(try fold.subst(s.ts, s.ts.get(sig.sig).sig.tys, v.args), .unknown),
                            depth,
                        );
                    }
                    hides_all = sig.suspends();
                    const hides_parts = use == .called and try s.partial(v.def, sig.sig);
                    const needs = if (s.paid != null) try outlives.formed(s.ts, s.q, v.def, true) else &.{};
                    if (needs.len == 0) {
                        const inner = try s.open(try fold.subst(s.ts, sig.sig, v.args), sig.regions, .fresh);
                        if (hides_parts) try s.inside(inner);
                        break :blk try s.land(s.ts.get(inner).sig.tys, .unknown);
                    }
                    var terms: ArrayList(Arg) = .empty;
                    try terms.append(s.a, .of(.ty, sig.sig));
                    for (needs) |n| {
                        try terms.appendSlice(
                            s.a,
                            &.{
                                .of(if (ty.isRegion(s.ts.tag(n.subject))) .region else .ty, n.subject),
                                .of(.region, n.bound),
                            },
                        );
                    }
                    const opened = s.ts.items(try s.open(
                        try fold.subst(s.ts, try s.ts.list(terms.items), v.args),
                        sig.regions,
                        .fresh,
                    ));
                    try s.form(v.def, v.args, needs, opened[1..], use);
                    if (hides_parts) try s.inside(opened[0].term());
                    break :blk try s.land(s.ts.get(opened[0].term()).sig.tys, .unknown);
                },
                .closure => try s.used(t),
                .coroutine_closure => {
                    const sig = try s.future(t, lent, .some);
                    if (use == .called) for (sig.inputs) |x| try s.formed(x.term(), depth);
                    return sig;
                },
                else => return null,
            };
            const items = s.ts.items(terms);
            const sig: Sig = .{ .inputs = items[0 .. items.len - 1], .output = items[items.len - 1].term() };
            if (use == .called) {
                // The body check records what a function asks of the parameters here, and not what a closure does.
                const outer = s.thorough;
                defer s.thorough = outer;
                if (s.ts.tag(t) == .closure and s.ts.flags(terms).has_param) s.thorough = true;
                for (items) |x| try s.formed(x.term(), depth);
            }
            if (hides_all and s.ts.tag(sig.output) != .alias) try s.lose(&.{ terms, t });
            return sig;
        }

        /// Arguments arrive as one tuple. What a trait names is equal, and a call may pass a subtype.
        fn pass(s: *S, tuple: T, sig: Sig, use: Use) !void {
            const k = s.ts.get(tuple);
            const given: []const Arg = if (k == .tuple) s.ts.items(k.tuple.elems) else &.{};
            if (k != .tuple or given.len != sig.inputs.len) {
                try s.lose(&.{ tuple, sig.output });
                for (sig.inputs) |x| try s.lose(&.{x.term()});
                return;
            }
            for (given, sig.inputs) |x, y| {
                try if (use == .proven) s.equate(x.term(), y.term()) else s.sub(x.term(), y.term());
            }
        }

        fn call(s: *S, callee: g.Operand, ops: []const g.Operand, dest: g.Place) !void {
            const args = try s.a.alloc(T, ops.len);
            for (args, ops) |*t, op| t.* = try s.operand(op);
            const into = try s.place(dest);
            if (s.plain(callee)) |key| return s.apply(try s.replayed(key, callee), args, into);
            var t = try s.operand(callee);
            var given: []const T = args;
            if (s.ts.get(t) == .fn_def and s.q.kind(s.ts.get(t).fn_def.def) == .closure) {
                // The closure itself comes first, and the rest can be one tuple.
                if (args.len == 0) return error.GapClosureCall;
                t = args[0];
                const lent = try s.node();
                while (s.ts.get(t) == .ref) : (t = s.ts.get(t).ref.ty) {
                    try s.edge(try s.free(s.ts.get(t).ref.region), lent);
                }
                given = args[1..];
                const sig = try s.callable(t, .called, .{ .during = lent }, 0) orelse return error.GapClosureCall;
                if (given.len == 1 and
                    s.ts.tag(given[0]) == .tuple and
                    (sig.inputs.len != 1 or s.ts.tag(sig.inputs[0].term()) != .tuple))
                {
                    try s.pass(given[0], sig, .called);
                    return s.sub(sig.output, into);
                }
                return s.apply(sig, given, into);
            }
            const sig = try s.callable(t, .called, .some, 0) orelse return error.GapRegionCallee;
            try s.apply(sig, given, into);
        }

        /// Null where the constraints of naming this function are not those of another call.
        fn plain(s: *S, op: g.Operand) ?Callee {
            if (op != .constant or
                op.constant.value != .zero_sized or
                op.constant.written.len != 0 or
                s.sought.count() != 0)
            {
                return null;
            }
            const t = op.constant.ty;
            if (s.ts.tag(t) != .fn_def or s.q.kind(s.ts.get(t).fn_def.def) == .closure) return null;
            const how: packed struct(u32) { returned: bool, guess: bool, outlives_only: bool, _: u29 = 0 } = .{
                .returned = s.out == .returned,
                .guess = s.guess,
                .outlives_only = s.outlives_only,
            };
            return .{ .t = t, .hidden = @intCast(s.hidden_types.count()), .how = @bitCast(how) };
        }

        /// The signature of a function for one call. The first call that leaves nothing but nodes and edges is
        /// recorded.
        fn replayed(s: *S, key: Callee, op: g.Operand) !Sig {
            const known = s.records.get(key);
            if (known != null and known.? != null) {
                const r = known.?.?;
                const base = s.nodes;
                if (compares) try s.compare(r, op) else {
                    if (r.nodes > (1 << 22) - base) return error.GapRegionCount;
                    s.nodes += r.nodes;
                    try s.replay(r, base, &s.rigid, &s.hard, &s.returned);
                }
                var w: Moved = .{ .s = s, .from = r.base, .len = r.nodes, .to = base };
                const items = s.ts.items(try w.visit(r.sig));
                return .{ .inputs = items[0 .. items.len - 1], .output = items[items.len - 1].term() };
            }
            const mark = s.marked();
            const starts = .{ s.nodes, s.rigid.items.len, s.hard.items.len, s.returned.items.len };
            const sig = try s.callable(try s.operand(op), .called, .some, 0) orelse return error.GapRegionCallee;
            if (!meta.eql(mark, s.marked())) return sig;
            for (s.rigid.items[starts[1]..]) |r| {
                if (r.fault == .thread_borrow or r.args != null or r.subject != null) return sig;
            }
            if (known == null and s.rigid.items.len != starts[1]) {
                try s.records.put(s.a, key, null);
                return sig;
            }
            const terms = try s.a.alloc(Arg, sig.inputs.len + 1);
            @memcpy(terms[0..sig.inputs.len], sig.inputs);
            terms[sig.inputs.len] = .of(.ty, sig.output);
            try s.records.put(s.a, key, .{
                .base = starts[0],
                .nodes = s.nodes - starts[0],
                .rigid = .{ .start = starts[1], .len = s.rigid.items.len - starts[1] },
                .hard = .{ .start = starts[2], .len = s.hard.items.len - starts[2] },
                .returned = .{ .start = starts[3], .len = s.returned.items.len - starts[3] },
                .sig = try s.ts.list(terms),
            });
            return sig;
        }

        /// What a call can leave besides nodes, edges and answers that are the same whenever they are asked for.
        fn marked(s: *const S) [7]usize {
            return .{
                s.due.items.len,    s.known.items.len, s.choices.items.len,   s.hidden_types.count(),
                s.promised.count(), s.interim,         @intFromBool(s.vague),
            };
        }

        fn replay(
            s: *S,
            r: Record,
            base: Node,
            rigid: *ArrayList(Rigid),
            hard: *ArrayList(Edge),
            returned: *ArrayList(Edge),
        ) !void {
            const w: Moved = .{ .s = s, .from = r.base, .len = r.nodes, .to = base };
            try rigid.ensureUnusedCapacity(s.a, r.rigid.len);
            for (s.rigid.items[r.rigid.start..][0..r.rigid.len]) |x| {
                var own_rigid = x;
                own_rigid.node = w.node(x.node);
                rigid.appendAssumeCapacity(own_rigid);
            }
            for ([_]Span{ r.hard, r.returned }, [_]*ArrayList(Edge){
                &s.hard,
                &s.returned,
            }, [_]*ArrayList(Edge){ hard, returned }) |span, from, to| {
                try to.ensureUnusedCapacity(s.a, span.len);
                for (from.items[span.start..][0..span.len]) |e|
                    to.appendAssumeCapacity(.{
                        .from = w.node(e.from),
                        .to = w.node(e.to),
                        .guess = e.guess,
                        .at = s.at,
                    });
            }
        }

        /// Walks, and expects the constraints of the record. An edge between nodes that both calls share can be there
        /// from the first one only, and so can a node without an edge.
        fn compare(s: *S, r: Record, op: g.Operand) !void {
            const base = s.nodes;
            var rigid: ArrayList(Rigid) = .empty;
            var hard: ArrayList(Edge) = .empty;
            var returned: ArrayList(Edge) = .empty;
            try s.replay(r, base, &rigid, &hard, &returned);
            const mark = s.marked();
            const starts = .{ s.rigid.items.len, s.hard.items.len, s.returned.items.len };
            const sig = try s.callable(try s.operand(op), .called, .some, 0) orelse return error.GapRegionCallee;
            var w: Moved = .{ .s = s, .from = r.base, .len = r.nodes, .to = base };
            const items = s.ts.items(try w.visit(r.sig));
            var same = s.nodes - base <= r.nodes and
                meta.eql(mark, s.marked()) and
                items.len - 1 == sig.inputs.len and
                items[items.len - 1].term() == sig.output;
            if (same) {
                for (items[0 .. items.len - 1], sig.inputs) |x, y| {
                    same = same and x.term() == y.term();
                }
            }
            same = same and rigid.items.len == s.rigid.items.len - starts[0];
            if (same) {
                for (rigid.items, s.rigid.items[starts[0]..]) |x, y| {
                    same = same and meta.eql(x, y);
                }
            }
            for ([_][]const Edge{ hard.items, returned.items }, [_][]const Edge{
                s.hard.items[starts[1]..],
                s.returned.items[starts[2]..],
            }) |want, have| {
                for (have) |e| same = same and holds(want, e);
                for (want) |e| same = same and (e.from < base and e.to < base or holds(have, e));
            }
            if (!same) return error.ReplayDiffers;
        }

        fn holds(list: []const Edge, e: Edge) bool {
            for (list) |x| if (x.from == e.from and x.to == e.to and x.guess == e.guess) return true;
            return false;
        }

        /// Puts the nodes of one call in the place of another's.
        const Moved = struct {
            s: *S,
            from: Node,
            len: Node,
            to: Node,

            fn node(w: Moved, n: Node) Node {
                return if (n >= w.from and n - w.from < w.len) n - w.from + w.to else n;
            }

            pub fn visit(w: *Moved, t: T) anyerror!T {
                const s = w.s;
                if (!s.ts.flags(t).has_infer) return t;
                if (s.ts.tag(t) == .re_infer) return s.term(w.node(s.ts.get(t).re_infer.id));
                const out = try fold.mapChildren(s.ts, t, w);
                if (out != t and s.landed.contains(t)) try s.landed.put(s.a, out, {});
                return out;
            }
        };

        fn apply(s: *S, sig: Sig, args: []const T, into: T) !void {
            // C variadic arguments have no declared type.
            if (args.len < sig.inputs.len) return error.GapCallArguments;
            for (args[0..sig.inputs.len], sig.inputs) |x, y| try s.sub(x, y.term());
            try s.sub(sig.output, into);
        }

        // The body.

        pub fn field(s: *S, t: T, variant: u32, index: u32, erased: ?T) anyerror!T {
            const key: Part = .{ .t = t, .variant = variant, .index = index };
            if (s.fields.get(key)) |known| return known;
            const out = switch (s.ts.get(t)) {
                .adt => |v| blk: {
                    const info = try s.q.adt(v.def);
                    if (variant >= info.variants.len or index >= info.variants[variant].fields.len) {
                        return error.GapRegionField;
                    }
                    break :blk try s.land(
                        try fold.subst(s.ts, try s.q.typeOf(info.variants[variant].fields[index]), v.args),
                        .unknown,
                    );
                },
                .tuple => |v| blk: {
                    const items = s.ts.items(v.elems);
                    if (index >= items.len) return error.GapRegionField;
                    break :blk items[index].term();
                },
                .closure, .coroutine, .coroutine_closure => blk: {
                    const items = s.ts.items(try s.captured(t));
                    if (index >= items.len) return error.GapRegionField;
                    break :blk items[index].term();
                },
                // An `x.[f]` of a type parameter. Its type depends on the loop, and has no region that the parameter
                // hides.
                .param => return if (erased) |known| try s.land(known, .unknown) else error.GapRegionField,
                else => return error.GapRegionField,
            };
            try s.fields.put(s.a, key, out);
            return out;
        }

        /// The type after one projection. A downcast chooses the variant of the next field.
        fn step(s: *S, t: T, p: g.Projection, variant: *u32) !T {
            defer if (p != .downcast) {
                variant.* = 0;
            };
            return switch (p) {
                .downcast => |v| blk: {
                    variant.* = v;
                    break :blk t;
                },
                .field => |f| try s.field(t, variant.*, f.index, f.ty),
                .subslice => |x| try @import("../paths.zig").part(s.ts, t, x),
                .index, .constant_index => element(s.ts.get(t)) orelse error.GapRegionIndex,
                .deref => switch (s.ts.get(t)) {
                    inline .ref, .ptr => |v| v.ty,
                    .adt => |v| if (s.ts.items(v.args).len != 0 and s.ts.items(v.args)[0].sort == .ty)
                        s.ts.items(v.args)[0].term()
                    else
                        error.GapRegionDeref,
                    else => error.GapRegionDeref,
                },
            };
        }

        pub fn place(s: *S, p: g.Place) !T {
            var t = s.locals[@backingInt(p.local)];
            var variant: u32 = 0;
            for (s.b.projection(p)) |x| t = try s.step(t, x, &variant);
            return t;
        }

        /// The reference that a constant of this body is. Its value is made in a body of its own,
        /// whose storage never ends, so what is borrowed there needs no loan.
        fn promoted(s: *S, index: u32) anyerror!T {
            const outer = .{ s.b, s.locals, s.borrows, s.at };
            defer s.b, s.locals, s.borrows, s.at = outer;
            s.b = s.b.promoted[index];
            try s.enter();
            try s.walk();
            for (s.b.claims) |v| {
                s.at = v.origin;
                try s.ascribe(v.place, v.ty, .co);
            }
            return s.locals[0];
        }

        /// The source gives the place this type.
        fn ascribe(s: *S, p: g.Place, t: T, w: Way) !void {
            // The caller of a closure owes that what goes in is well formed, so here it only has to be possible:
            // `&'a &'b u8` asks nothing, a bound by `'static` does.
            const param = p.path.len == 0 and @backingInt(p.local) != 0 and @backingInt(p.local) <= s.b.args;
            const wanted = try if (param) s.declared(t, .fresh) else s.said(t);
            try if (param) s.allows(wanted) else s.formed(wanted, 0);
            try s.relate(try s.place(p), wanted, w, 0);
        }

        /// Whether shorter lifetimes than those of `t` meet all its outlives bounds. Its caller proves the traits.
        fn allows(s: *S, t: T) !void {
            const copy = try s.land(try s.erase(t), .fresh);
            for (try s.all(t), try s.all(copy)) |x, y| try s.edge(x.node, y.node);
            const outer = s.outlives_only;
            defer s.outlives_only = outer;
            s.outlives_only = true;
            try s.formed(copy, 0);
        }

        /// A copy of a value of this type needs `Copy` for the lifetimes that the value has.
        fn copied(s: *S, t: T) !void {
            if (!s.guarded) return;
            switch (s.ts.tag(t)) {
                .adt, .tuple, .array, .closure, .coroutine_closure, .alias, .pattern => {},
                else => return,
            }
            if (try s.quiet(t)) return;
            const tr = s.q.lang(.copy) orelse return error.GapCopyLangItem;
            try s.prove(try s.ts.traitGoal(tr, try s.ts.list(&.{.of(.ty, t)})), 0);
        }

        fn operand(s: *S, op: g.Operand) anyerror!T {
            const c = switch (op) {
                .copy => |p| {
                    const t = try s.place(p);
                    try s.copied(t);
                    return t;
                },
                .move => |p| return s.place(p),
                .constant => |c| c,
            };
            const t = try s.land(c.ty, .fresh);
            switch (c.value) {
                .zero_sized => switch (s.ts.get(t)) {
                    // A function that is never called still owes its bounds.
                    inline .fn_def, .adt => |v, is| {
                        try s.demand(v.def, v.args, 0);
                        // `B` of `fn map<B, F: FnMut(A) -> B>(f: F)` can be in no type of the signature.
                        if (is == .fn_def) {
                            for (s.ts.items(v.args)) |arg| if (arg.sort == .ty) try s.formed(arg.term(), 0);
                        }
                        try s.follow(c.written, v.def, v.args);
                    },
                    else => {},
                },
                .term => |v| if (s.ts.tag(v) == .ct_param and !try s.quiet(t)) {
                    const generics = try s.q.generics(s.item);
                    const index = s.ts.field(v, .ct_param, .index);
                    // Inline members follow the declared parameters. Their values
                    // have no declaration and each expanded copy is checked anew.
                    if (index >= generics.count()) {
                        if (s.ts.tag(t) != .ref or s.ts.field(t, .ref, .mutability) != .not) return error.GapMemberLoop;
                        const inner = s.ts.field(t, .ref, .ty);
                        if (inner == T.prim(.str) or
                            (s.ts.tag(inner) == .param and s.ts.field(inner, .param, .index) == index))
                        {
                            return t;
                        }
                        return error.GapMemberLoop;
                    }
                    const param = generics.at(index);
                    try s.sub(try s.declared(try param.constType(s.q), .unknown), t);
                },
                .bytes, .assembly => {},
                .static => |def| try s.address(def, t),
                .item => |v| if (v.promoted) |index| {
                    try s.sub(try s.promoted(index), t);
                } else {
                    const args = try s.land(v.args, .fresh);
                    try s.demand(v.def, args, 0);
                    try s.follow(c.written, v.def, args);
                    if (!try s.quiet(t)) {
                        const block = s.q.kind(v.def) == .anon_const;
                        const narrow = block and try s.eternal(v.def);
                        const given = try s.land(
                            try fold.subst(s.ts, try s.q.typeOf(v.def), args),
                            if (!block) .unknown else if (narrow) .eternal else .fresh,
                        );
                        if (block) try s.formed(given, 0);
                        const guess = s.guess;
                        defer s.guess = guess;
                        // It can also be right for others that depend on each other.
                        s.guess = guess or narrow;
                        try s.sub(given, t);
                    }
                },
            }
            return t;
        }

        /// Where the block has no graph, its own check says why.
        fn eternal(s: *S, block: Def) !bool {
            if (comptime !@hasDecl(meta.Child(Q), "graph")) return false;
            return switch ((try @import("../stored.zig").graph(s.q, block, false)).*) {
                .family => |f| f.body.head.eternal,
                .fault, .refused => false,
            };
        }

        /// The arguments of `def` have the lifetimes that the source gives them, in types that are well formed.
        fn follow(s: *S, r: g.WrittenRange, def: Def, args: T) !void {
            for (s.b.written[r.start..][0..r.len]) |w| {
                const wanted = try if (w.is == .signature) s.declared(w.ty, .fresh) else s.said(w.ty);
                // A closure takes its signature to be well formed, and nothing asks the body around it.
                if (w.is != .signature) try s.formed(wanted, 0);
                switch (w.is) {
                    .args => {
                        const given = s.ts.items(wanted);
                        const have = s.ts.items(args);
                        if (given.len > have.len) return error.InvalidAnnotation;
                        for (given, have[0..given.len]) |x, y| try s.equate(x.term(), y.term());
                    },
                    .owner => {
                        const parent = s.q.parent(def) orelse return error.InvalidAnnotation;
                        const self = switch (s.q.kind(def)) {
                            .struct_, .enum_, .union_ => try s.q.typeOf(def),
                            .constructor => try s.q.typeOf(if (s.q.kind(parent) == .variant)
                                s.q.parent(parent) orelse return error.InvalidAnnotation
                            else
                                parent),
                            else => (try s.q.impl(parent)).self,
                        };
                        try s.equate(wanted, try s.land(try fold.subst(s.ts, self, args), .unknown));
                    },
                    // `args` has those that the closure has.
                    .signature => {
                        const given = s.ts.items(wanted);
                        const have = s.ts.items(args);
                        if (given.len != have.len) return error.InvalidAnnotation;
                        for (given, have) |x, y| try s.equate(x.term(), y.term());
                        // Its body asks this of the parameters. See `ascribe`.
                        try s.allows(given[given.len - 1].term());
                    },
                }
            }
        }

        fn address(s: *S, def: Def, t: T) !void {
            if (try s.quiet(t)) return;
            const pointee = try s.land(try s.q.typeOf(def), .unknown);
            switch (s.ts.get(t)) {
                inline .ref, .ptr => |v| try s.equate(pointee, v.ty),
                else => try s.lose(&.{t}),
            }
        }

        fn borrow(s: *S, at: usize, p: g.Place, into: T) !void {
            const dest = s.ts.get(into);
            if (dest != .ref) return error.GapBorrowType;
            const region = try s.free(dest.ref.region);
            s.borrows[at] = region;
            const steps = s.b.projection(p);
            const types = try s.a.alloc(T, steps.len + 1);
            types[0] = s.locals[@backingInt(p.local)];
            var variant: u32 = 0;
            for (steps, 0..) |x, i| types[i + 1] = try s.step(types[i], x, &variant);
            const lent = try s.ts.make(.{ .ref = .{
                .ty = types[steps.len],
                .region = dest.ref.region,
                .mutability = dest.ref.mutability,
            } });
            try s.sub(lent, into);
            // Below a shared reference nothing changes, so only its own region
            // bounds the new one. A raw pointer has none.
            var i = steps.len;
            while (i != 0) {
                i -= 1;
                if (steps[i] != .deref) continue;
                switch (s.ts.get(types[i])) {
                    .ref => |v| {
                        try s.edge(try s.free(v.region), region);
                        if (v.mutability == .not) return;
                    },
                    .ptr => return,
                    else => {},
                }
            }
        }

        fn cast(s: *S, kind: g.CastKind, from: T, into: T) !void {
            switch (kind) {
                .int_to_int,
                .float_to_int,
                .int_to_float,
                .float_to_float,
                .fn_ptr_to_ptr,
                .expose_address,
                .with_exposed_provenance,
                => {},
                .member => {
                    const whole = s.ts.get(from);
                    const part = s.ts.get(into);
                    if (whole != .ref or part != .ref) return error.GapMemberLoop;
                    try s.relate(whole.ref.region, part.ref.region, .co, 0);
                },
                .unsize => try s.unsize(from, into, 0),
                .reify_fn, .unsafe_fn, .closure_fn => {
                    const to = s.ts.get(into);
                    if (to != .fn_ptr) return s.lose(&.{ from, into });
                    const wanted = try s.called(to.fn_ptr, from);
                    // The binder of a pointer cannot say what its lifetimes promise each other, and one without a
                    // binder can pass no promise on.
                    const sig = try s.callable(from, if (to.fn_ptr.regions == 0) .called else .proven, .some, 0) orelse
                        return s.lose(&.{ from, into });
                    if (wanted.len != sig.inputs.len + 1) return s.lose(&.{ from, into });
                    for (sig.inputs, wanted[0..sig.inputs.len]) |x, y| try s.sub(y.term(), x.term());
                    try s.sub(sig.output, wanted[sig.inputs.len].term());
                },
                .ptr_to_ptr => {
                    // Pointers may change their pointee and its lifetimes, but no vtable may outlive its type.
                    const p = s.ts.get(from);
                    const k = s.ts.get(into);
                    if (p != .ptr or k != .ptr) return error.GapPointerCast;
                    const old = s.ts.get(try s.tail(p.ptr.ty));
                    const new = s.ts.get(try s.tail(k.ptr.ty));
                    if (old != .dynamic or new != .dynamic) return;
                    // The table of an object without methods says nothing about its lifetimes but their end.
                    if (try evidence.table(s.a, s.ts, new.dynamic) == T.no_args) {
                        return s.relate(old.dynamic.region, new.dynamic.region, .co, 0);
                    }
                    try s.relate(
                        try evidence.table(s.a, s.ts, old.dynamic),
                        try evidence.table(s.a, s.ts, new.dynamic),
                        .co,
                        0,
                    );
                },
                .transmute, .dyn_star => try s.lose(&.{ from, into }),
            }
        }

        /// What the end of a value of `t` is, which says what a pointer to it carries.
        fn tail(s: *S, t: T) !T {
            var at = t;
            for (0..max_depth) |_| switch (s.ts.get(at)) {
                .adt => |v| {
                    const info = try s.q.adt(v.def);
                    if (info.kind != .struct_ or info.variants[0].fields.len == 0) return at;
                    at = try s.field(at, 0, @intCast(info.variants[0].fields.len - 1), null);
                },
                .tuple => |v| {
                    const elems = s.ts.items(v.elems);
                    if (elems.len == 0) return at;
                    at = elems[elems.len - 1].term();
                },
                else => return at,
            };
            return error.GapRegionDepth;
        }

        fn unsize(s: *S, x: T, y: T, depth: usize) anyerror!void {
            if (depth >= max_depth) return s.lose(&.{ x, y });
            // The impls of these traits say no more than the steps below.
            if (s.paid != null) {
                inline for (.{ .unsize, .coerce_unsized, .dispatch_from_dyn }) |item| {
                    if (s.q.lang(item)) |tr| {
                        try s.pay(try s.ts.traitGoal(tr, try s.ts.list(&.{ .of(.ty, x), .of(.ty, y) })));
                    }
                }
            }
            const p = s.ts.get(x);
            const k = s.ts.get(y);
            // The solver found a wrapper's coercion through impls, and each of them is owed.
            if (s.paid != null and (p == .ref or p == .adt)) if (s.q.lang(.coerce_unsized)) |tr|
                if (try s.select(tr, try s.ts.list(&.{ .of(.ty, x), .of(.ty, y) }), depth) != null) return;
            // Below a pointer, only the bound of an object can become shorter.
            const same = p != .ref and p != .ptr and try s.erase(x) == try s.erase(y);
            if (same and !try s.objectEnd(x)) return if (depth == 0 or k == .dynamic) s.sub(x, y) else s.equate(x, y);
            if (k == .dynamic) {
                if (p == .dynamic) {
                    try s.relate(p.dynamic.region, k.dynamic.region, .co, 0);
                } else try s.outlive(x, try s.free(k.dynamic.region), 0);
                // The solver owes the quantified predicate. Let prove record it before opening its binder.
                for (s.ts.items(k.dynamic.preds)) |pred| {
                    const goal = try evidence.existential(s, x, pred.term(), k.dynamic.regions);
                    try s.prove(goal, depth + 1);
                }
                return;
            }
            switch (p) {
                .ref => |v| switch (k) {
                    .ref => |w| {
                        try s.edge(try s.free(v.region), try s.free(w.region));
                        return s.unsize(v.ty, w.ty, depth + 1);
                    },
                    .ptr => |w| return s.unsize(v.ty, w.ty, depth + 1),
                    else => {},
                },
                .ptr => |v| if (k == .ptr) return s.unsize(v.ty, k.ptr.ty, depth + 1),
                .array => |v| if (k == .slice) return s.equate(v.elem, k.slice.elem),
                .adt => |v| if (k == .adt and v.def == k.adt.def) {
                    for (s.ts.items(v.args), s.ts.items(k.adt.args)) |a, b| {
                        if (a.sort == .region or
                            !same and a.sort == .ty and try s.erase(a.term()) == try s.erase(b.term()))
                        {
                            try s.equate(a.term(), b.term());
                        }
                    }
                    // Only the last field has another type.
                    const info = try s.q.adt(v.def);
                    if (info.kind != .struct_ or info.variants[0].fields.len == 0) return s.lose(&.{ x, y });
                    const last: u32 = @intCast(info.variants[0].fields.len - 1);
                    if (same) {
                        for (0..last) |i| {
                            try s.equate(try s.field(x, 0, @intCast(i), null), try s.field(y, 0, @intCast(i), null));
                        }
                    }
                    return s.unsize(try s.field(x, 0, last, null), try s.field(y, 0, last, null), depth + 1);
                },
                else => {},
            }
            try s.lose(&.{ x, y });
        }

        fn aggregate(s: *S, kind: g.Aggregate, ops: []const g.Operand, into: T) !void {
            switch (kind) {
                .adt => |v| {
                    const k = s.ts.get(into);
                    if (k != .adt) return error.GapAggregateType;
                    try s.demand(v.def, k.adt.args, 0);
                    // A value with written lifetimes can still go to a place with shorter ones.
                    const made = if (v.written.len == 0) into else try s.land(try s.erase(into), .fresh);
                    try s.follow(v.written, v.def, s.ts.get(made).adt.args);
                    for (ops, 0..) |op, i| {
                        try s.sub(
                            try s.operand(op),
                            try s.field(made, v.variant, v.active_field orelse @intCast(i), null),
                        );
                    }
                    try s.sub(made, into);
                },
                .array, .tuple => for (ops, 0..) |op, i| {
                    const k = s.ts.get(into);
                    try s.sub(
                        try s.operand(op),
                        if (k == .tuple)
                            try s.field(into, 0, @intCast(i), null)
                        else
                            element(k) orelse return error.GapAggregateType,
                    );
                },
                .closure => |v| {
                    if (v.written.len != 0) try s.follow(v.written, v.def, try s.used(into));
                    try s.enclose(v.def, ops, into);
                },
                .coroutine => |v| try s.enclose(v.def, ops, into),
                .raw_ptr => for (ops) |op| try s.lose(&.{ try s.operand(op), into }),
            }
        }

        /// The value of a closure or a coroutine, whose body has said what it needs.
        fn enclose(s: *S, def: Def, ops: []const g.Operand, into: T) !void {
            const mine = try s.hidden(s.ts.get(into)) orelse return error.GapClosureInfo;
            for (ops, 0..) |op, i| try s.sub(try s.operand(op), try s.field(into, 0, @intCast(i), null));
            const before = s.guess;
            defer s.guess = before;
            s.guess = true;
            try s.enclosed(s.ts.get(into));
            s.guess = before;
            // Its own body only makes the future, which one call for any lifetimes checks.
            if (s.ts.tag(into) == .coroutine_closure) {
                _ = try s.future(into, .{ .during = try s.placeholder(.lifetime) }, .every);
                return;
            }
            try s.owes(def, mine);
        }

        /// What the body of a closure or a coroutine needs of its hidden regions.
        fn owes(s: *S, def: Def, mine: []const Arg) !void {
            const before = s.guess;
            defer s.guess = before;
            const needs = s.needs orelse {
                s.guess = true;
                const all_of_it = try s.free(mine[mine.len - 1].term());
                for (mine) |arg| try s.both(try s.free(arg.term()), all_of_it);
                return;
            };
            for (needs.get(def) orelse return error.GapClosureNeeds) |need| {
                s.guess = before or need.guess;
                const to = try s.end(mine, need.to);
                switch (need.from) {
                    .subject => |t| {
                        var w: Ends = .{ .s = s, .ts = s.ts, .mine = mine };
                        try s.outlive(try w.visit(t), to, 0);
                    },
                    else => try s.edge(try s.end(mine, need.from), to),
                }
            }
        }

        fn end(s: *S, mine: []const Arg, x: End) !Node {
            return switch (x) {
                .static => static,
                .shared => |i| s.rigid.items[i].node,
                .hidden => |i| s.free(mine[i].term()),
                .subject => |t| s.subject(t),
            };
        }

        const Ends = struct {
            s: *S,
            ts: ty.Types,
            mine: []const Arg,

            pub fn visit(w: *Ends, t: T) anyerror!T {
                if (!w.ts.flags(t).has_infer) return t;
                const k = w.ts.get(t);
                return if (k == .re_infer)
                    w.s.term(try w.s.end(w.mine, .decode(k.re_infer.id)))
                else
                    fold.mapChildren(w.ts, t, w);
            }
        };

        /// A closure sees the generics of the item around it as they are.
        fn enclosed(s: *S, k: ty.Kind) !void {
            const args = s.ts.items((try madeOf(k)).args);
            const generic = s.ts.items(s.generic);
            if (args.len < generic.len) return error.GapClosureGenerics;
            for (args[0..generic.len], generic) |x, y| if (x.sort != .const_) try s.equate(x.term(), y.term());
        }

        fn assign(s: *S, at: usize, dest: g.Place, rv: g.Rvalue) !void {
            const into = try s.place(dest);
            switch (rv) {
                .use => |op| try s.sub(try s.operand(op), into),
                .repeat => |v| {
                    const t = try s.operand(v.value);
                    const len = s.ts.get(v.len);
                    // One element takes the value itself, and a constant is made anew for each.
                    const once = len == .ct_int and
                        len.ct_int.w0 <= 1 and
                        len.ct_int.w1 | len.ct_int.w2 | len.ct_int.w3 == 0;
                    if (v.value == .move and !once) try s.copied(t);
                    try s.sub(t, element(s.ts.get(into)) orelse return error.GapAggregateType);
                },
                .ref => |v| try s.borrow(at, v.place, into),
                .raw_ref => |v| {
                    const k = s.ts.get(into);
                    if (k != .ptr) return error.GapBorrowType;
                    try s.relate(try s.place(v.place), k.ptr.ty, if (v.mutability == .mut) .exact else .co, 0);
                },
                .thread_local => |def| {
                    try s.address(def, into);
                    const k = s.ts.get(into);
                    if (k != .ref) return;
                    const n = try s.node();
                    try s.rigid.append(s.a, .{ .node = n, .fault = .thread_borrow });
                    try s.edge(n, try s.free(k.ref.region));
                },
                .cast => |v| {
                    const from = try s.operand(v.value);
                    const a = s.ts.get(from);
                    const b = s.ts.get(into);
                    if (v.coerced and a == .ptr and b == .ptr) {
                        const array = s.ts.get(a.ptr.ty);
                        const first = array == .array and try s.erase(array.array.elem) == try s.erase(b.ptr.ty);
                        try s.relate(if (first) array.array.elem else a.ptr.ty, b.ptr.ty, .co, 0);
                    } else try s.cast(v.kind, from, into);
                },
                inline .binary, .checked, .unchecked => |v| {
                    const left = try s.operand(v.lhs);
                    const right = try s.operand(v.rhs);
                    // Compared pointers have one type in common.
                    if (s.ts.tag(left) == .ptr and s.ts.tag(right) == .ptr and !try s.quiet(left)) {
                        const common = try s.land(try s.erase(left), .fresh);
                        try s.sub(left, common);
                        try s.sub(right, common);
                    }
                    if (!try s.quiet(into)) try s.sub(left, into);
                },
                .unary => |v| {
                    const from = try s.operand(v.value);
                    if (!try s.quiet(into)) try s.lose(&.{ from, into });
                },
                .aggregate => |v| try s.aggregate(v.kind, s.b.operands[v.fields.start..][0..v.fields.len], into),
                .discriminant, .size_of, .align_of, .runtime_check => {},
            }
        }

        fn bounds(s: *S) !void {
            // A closure sees the generics of the item around it. A constant in a header would need its own value for
            // the header's bounds.
            var item = s.b.owner;
            for (0..64) |_| switch (s.q.kind(item)) {
                .closure, .anon_const => {
                    if (try @import("../../body/check/calls.zig").alone(s.q, item)) break;
                    item = s.q.parent(item) orelse break;
                },
                else => break,
            } else return error.GapRegionParentDepth;
            s.item = item;
            const instance = s.args != T.no_args;
            const args = try s.a.dupe(Arg, s.ts.items(if (instance) s.args else try s.q.identity(item)));
            for (args) |*arg| {
                if (arg.sort == .region) {
                    arg.* = .of(.region, try s.term(try s.universal()));
                } else if (instance) {
                    arg.* = .of(arg.sort, try s.land(arg.term(), .universal));
                }
            }
            s.generic = try s.ts.list(args);
            // Every body of a family makes the same nodes in the same order, so that a closure can owe a
            // relation between them to the body around it.
            switch (s.q.kind(item)) {
                .fn_, .assoc_fn => {
                    const late = try s.boundRegions((try s.q.signature(item)).regions, .universal);
                    s.late = try s.ts.list(late);
                },
                else => {},
            }
            for (args) |arg| {
                if (arg.sort == .ty and s.ts.tag(arg.term()) == .param) {
                    _ = try s.subject(arg.term());
                }
            }
            var preds: ArrayList(T) = .empty;
            var erased: ArrayList(Arg) = .empty;
            var d = item;
            for (0..64) |_| {
                switch (s.q.kind(d)) {
                    .fn_, .assoc_fn, .impl, .trait, .const_, .assoc_const => {},
                    else => break,
                }
                for (try s.q.predicates(d)) |p| {
                    const bound = try fold.subst(s.ts, p, s.generic);
                    try erased.append(s.a, .of(.ty, try outlives.eraseBound(s.ts, p)));
                    try preds.append(s.a, bound);
                }
                if (s.q.kind(d) == .trait) {
                    const own_args = try query.front(s.q, s.ts, d, s.generic);
                    try preds.append(s.a, try s.ts.traitGoal(d, own_args));
                    try erased.append(s.a, .of(.ty, try s.ts.traitGoal(d, try s.erase(own_args))));
                }
                // An item inside a function body does not see the function's generics.
                if ((try s.q.generics(d)).parent == null) break;
                d = s.q.parent(d) orelse break;
            } else return error.GapRegionParentDepth;
            if (!instance) s.erased_env = try s.ts.list(erased.items);
            s.env = try s.rows(preds.items);
            // `Self::Item` in a bound is found by its value, which other bounds can give.
            var changed = false;
            for (preds.items) |*p| {
                if (s.ts.flags(p.*).has_alias) {
                    const valued = try s.landPred(p.*);
                    changed = changed or valued != p.*;
                    p.* = valued;
                }
            }
            if (changed) s.env = try s.rows(preds.items);
            for (preds.items) |p| {
                if (outlives.is(s.ts, p)) {
                    if (try s.longest(p)) |bound| switch (s.ts.get(bound)) {
                        .outlives_region => |v| try s.known.append(s.a, .{
                            .at = s.at,
                            .from = try s.free(v.a),
                            .to = try s.free(v.b),
                        }),
                        .outlives_ty => |v| try s.promise(v.ty, try s.free(v.region), 0),
                        else => unreachable,
                    } else {
                        s.vague = true;
                    }
                }
            }
            // Whoever chose the types of an instance proved them well formed.
            if (instance) for (args) |arg| if (arg.sort == .ty) try s.implied(arg.term(), 0);
            var above: ArrayList(T) = .empty;
            for (s.env) |row| try s.inherited(row, &above);
            for (above.items) |p| {
                try s.promise(s.ts.get(p).outlives_ty.ty, try s.free(s.ts.get(p).outlives_ty.region), 0);
            }
            if (s.q.kind(d) == .impl) {
                const imp = try s.q.impl(d);
                try s.implied(try s.land(try fold.subst(s.ts, imp.self, s.generic), .unknown), 0);
                if (imp.trait) |tr| try s.implied(try s.land(try fold.subst(s.ts, tr.args, s.generic), .unknown), 0);
            }
        }

        /// A bound without its binder, or null when what outlives names a bound lifetime.
        fn longest(s: *S, p: T) !?T {
            const outer = switch (s.ts.get(p)) {
                .outlives_region => |v| v.regions != 0 and s.ts.flags(v.a).outer != 0,
                .outlives_ty => |v| v.regions != 0 and s.ts.flags(v.ty).outer != 0,
                .is_trait => |v| v.regions != 0 and s.ts.flags(s.ts.items(v.args)[0].term()).outer != 0,
                else => false,
            };
            return if (outer) null else try s.instantiate(p, .static);
        }

        /// The lifetimes that the traits of an object ask of it, which its own bound must outlive.
        fn kept(s: *S, t: T) ![]const T {
            var list: ArrayList(T) = .empty;
            for (try s.own(t)) |row| {
                if (s.ts.tag(row.pred) != .is_trait) continue;
                for (try s.q.superPredicates(row.def)) |sup| {
                    if (s.ts.tag(sup) == .outlives_ty) {
                        const x = s.ts.get(try fold.subst(s.ts, sup, s.ts.get(row.pred).is_trait.args)).outlives_ty;
                        // `for<'x> Tr<'x>` with `trait Tr<'l>: 'l` asks nothing. Nor does one that the object binds.
                        if (x.ty != t or s.ts.tag(x.region) == .re_bound) continue;
                        try list.append(s.a, x.region);
                    }
                }
            }
            return list.items;
        }

        /// The `Self: 'r` bounds of the trait in a row: `trait P: 'static`.
        fn inherited(s: *S, row: Row, list: *ArrayList(T)) !void {
            if (s.ts.tag(row.pred) != .is_trait or s.ts.get(row.pred).is_trait.polarity != .positive) return;
            const supers = try s.q.superPredicates(row.def);
            for (supers) |sup| {
                if (s.ts.tag(sup) == .outlives_ty) {
                    const p = try s.longest(row.pred) orelse {
                        s.vague = true;
                        return;
                    };
                    if (try s.longest(try fold.subst(s.ts, sup, s.ts.get(p).is_trait.args))) |bound| {
                        try list.append(s.a, bound);
                    }
                }
            }
        }

        /// What an opaque type or a projection outlives by its own declaration.
        fn lasts(s: *S, t: T) ![]const T {
            if (s.lasting.get(t)) |known| return known;
            const v = s.ts.get(t).alias;
            const args = try query.front(s.q, s.ts, v.def, v.args);
            var list: ArrayList(T) = .empty;
            for (try s.q.itemBounds(v.def)) |p| {
                if (s.ts.tag(p) == .outlives_ty) {
                    if (try s.longest(try fold.subst(s.ts, p, args))) |bound| try list.append(s.a, bound);
                }
            }
            for (try s.own(t)) |row| try s.inherited(row, &list);
            const erased = try s.erase(t);
            var n: usize = 0;
            for (list.items) |p| {
                if (try s.erase(s.ts.get(p).outlives_ty.ty) == erased) {
                    list.items[n] = s.ts.get(p).outlives_ty.region;
                    n += 1;
                }
            }
            list.items.len = n;
            try s.lasting.put(s.a, t, list.items);
            return list.items;
        }

        /// The caller proved that `t` outlives `r`, so each part of it does.
        fn promise(s: *S, t: T, r: Node, above: usize) anyerror!void {
            if (above >= max_depth) return error.GapRegionDepth;
            switch (s.ts.get(t)) {
                .re_infer, .re_static => try s.known.append(s.a, .{ .at = s.at, .from = try s.free(t), .to = r }),
                .param => try s.known.append(s.a, .{ .at = s.at, .from = try s.subject(t), .to = r }),
                // Its arguments may live shorter than its value.
                .alias => |v| if (v.kind != .projection or s.ts.flags(t).outer != 0) {
                    s.vague = true;
                } else {
                    const slot = try s.promised.getOrPut(s.a, try s.erase(t));
                    if (!slot.found_existing) slot.value_ptr.* = .empty;
                    if (std.mem.findScalar(T, slot.value_ptr.items, t) == null) try slot.value_ptr.append(s.a, t);
                    try s.known.append(s.a, .{ .at = s.at, .from = try s.subject(t), .to = r });
                },
                .ref => |v| {
                    try s.promise(v.region, r, above + 1);
                    try s.promise(v.ty, r, above + 1);
                },
                // Only what a value captures matters.
                .closure, .coroutine, .coroutine_closure => for (s.ts.items(try s.captured(t))) |arg|
                    try s.promise(arg.term(), r, above + 1),
                inline .ptr, .pattern => |v| try s.promise(v.ty, r, above + 1),
                inline .slice, .array => |v| try s.promise(v.elem, r, above + 1),
                .tuple => |v| for (s.ts.items(v.elems)) |arg| try s.promise(arg.term(), r, above + 1),
                .adt => |v| for (s.ts.items(v.args)) |arg|
                    if (arg.sort != .const_) try s.promise(arg.term(), r, above + 1),
                // `outlive` asks this of every part too, in an object's bounds and a signature.
                else => {
                    var w: Promise = .{ .s = s, .r = r, .depth = above + 1 };
                    _ = try fold.mapChildren(s.ts, t, &w);
                },
            }
        }

        const Promise = struct {
            s: *S,
            r: Node,
            depth: usize,

            pub fn visit(w: *Promise, t: T) anyerror!T {
                try w.s.promise(t, w.r, w.depth);
                return t;
            }
        };

        /// A type in the signature is well formed, which proves its own bounds.
        fn implied(s: *S, t: T, above: usize) anyerror!void {
            if (above >= max_depth) return error.GapRegionDepth;
            const depth = above + 1;
            // The language asks nothing about a type that names a binder.
            const bound = s.ts.flags(t).outer != 0;
            switch (s.ts.get(t)) {
                .ref => |v| {
                    if (!bound) try s.promise(v.ty, try s.free(v.region), 0);
                    try s.implied(v.ty, depth);
                },
                .adt => |v| {
                    if (!bound) {
                        for ([_][]const T{ try s.q.predicates(v.def), try s.q.inferredOutlives(v.def) }) |list| {
                            for (list) |p| switch (s.ts.get(try fold.subst(s.ts, p, v.args))) {
                                .outlives_region => |x| if (x.regions == 0)
                                    try s.known.append(s.a, .{
                                        .at = s.at,
                                        .from = try s.free(x.a),
                                        .to = try s.free(x.b),
                                    }),
                                .outlives_ty => |x| if (x.regions == 0)
                                    try s.promise(try s.land(x.ty, .unknown), try s.free(x.region), 0),
                                else => {},
                            };
                        }
                    }
                    for (s.ts.items(v.args)) |arg| try s.implied(arg.term(), depth);
                },
                .list => |args| for (args) |arg| try s.implied(arg.term(), depth),
                .tuple => |v| try s.implied(v.elems, depth),
                .alias => |v| {
                    if (!bound) {
                        for (try outlives.behind(s.ts, s.q, v, .item)) |b| {
                            try s.promise(try s.land(b.subject, .unknown), try s.free(b.bound), 0);
                        }
                    }
                    try s.implied(v.args, depth);
                },
                inline .ptr, .pattern => |v| try s.implied(v.ty, depth),
                inline .slice, .array => |v| try s.implied(v.elem, depth),
                // Whoever named the function around the closure, or the function itself, chose these for it.
                inline .closure, .coroutine, .coroutine_closure, .fn_def => |v| try s.implied(v.args, depth),
                .fn_ptr, .sig, .dynamic, .exists_trait, .exists_projection => {
                    if (s.ts.tag(t) == .dynamic and !bound) for (try s.kept(t)) |r|
                        try s.known.append(s.a, .{
                            .at = s.at,
                            .from = try s.free(s.ts.get(t).dynamic.region),
                            .to = try s.free(r),
                        });
                    var w: Implied = .{ .s = s, .depth = depth };
                    _ = try fold.mapChildren(s.ts, t, &w);
                },
                else => {},
            }
        }

        /// The traits that `def` asks for hold, so what their impls ask of a lifetime does too.
        fn presumed(s: *S, def: Def, args: T, above: usize) anyerror!void {
            if (above >= max_depth) return error.GapRegionDepth;
            for (try s.q.predicates(def)) |p| switch (s.ts.get(try fold.subst(s.ts, p, args))) {
                .is_trait => |x| if (x.regions == 0 and
                    x.polarity == .positive and
                    !outlives.indifferent(s.q.langOf(x.trait)))
                {
                    const of = try s.land(x.args, .unknown);
                    const found = try s.picked(x.trait, of) orelse continue;
                    try s.presumed(found.def, found.args, above + 1);
                },
                .outlives_ty => |x| if (above != 0 and x.regions == 0)
                    try s.promise(try s.land(x.ty, .unknown), try s.free(x.region), 0),
                .outlives_region => |x| if (above != 0 and x.regions == 0)
                    try s.known.append(s.a, .{ .at = s.at, .from = try s.free(x.a), .to = try s.free(x.b) }),
                else => {},
            };
        }

        const Implied = struct {
            s: *S,
            depth: usize,

            pub fn visit(w: *Implied, t: T) anyerror!T {
                try w.s.implied(t, w.depth);
                return t;
            }
        };

        fn signature(s: *S) !void {
            const ret = s.locals[0];
            const params = s.locals[1..][0..s.b.args];
            const owner = s.b.owner;
            sw: switch (s.q.kind(owner)) {
                .fn_, .assoc_fn => {
                    if (s.coroutine != null) continue :sw .closure;
                    const sig = try s.q.signature(owner);
                    const tys = s.ts.items(s.ts.get(try s.declared(sig.sig, .unknown)).sig.tys);
                    const variadic = s.ts.field(sig.sig, .sig, .flags).variadic;
                    if (tys.len == 0 or tys.len != params.len + @as(usize, @intFromBool(!variadic))) {
                        return error.GapRegionSignature;
                    }
                    const fixed = tys.len - 1;
                    // The cursor borrows this call's frame independently of every named input.
                    if (variadic) try s.distinct(params[fixed]);
                    for (tys) |t| {
                        try s.implied(t.term(), 0);
                        var inner = t.term();
                        while (s.ts.tag(inner) == .ref) inner = s.ts.get(inner).ref.ty;
                        if (s.ts.tag(inner) == .adt) {
                            const v = s.ts.get(inner).adt;
                            if (try @import("compat.zig").promises(s.ts, s.q, owner, v.def)) {
                                try s.presumed(v.def, v.args, 0);
                            }
                        }
                    }
                    // What an argument of a projection needs is known even where its value leaves it out.
                    if (s.ts.flags(sig.sig).has_alias)
                        try s.implied(
                            s.ts.get(try fold.open(s.ts, try fold.subst(s.ts, sig.sig, s.generic), s.late)).sig.tys,
                            0,
                        );
                    try s.settle();
                    for (tys[0..fixed], params[0..fixed]) |x, y| try s.equate(x.term(), y);
                    s.out = .returned;
                    try s.sub(ret, tys[fixed].term());
                },
                .closure => {
                    // `owe` hands to the enclosing body all that it can name.
                    if (s.needs == null) s.vague = true;
                    if (params.len == 0) return error.GapRegionSignature;
                    const whole = if (s.coroutine) |t| try s.land(t, .fresh) else params[0];
                    const k = s.ts.get(whole);
                    if (k == .ref) try s.distinct(k.ref.region);
                    var self = s.ts.get(if (k == .ref) k.ref.ty else whole);
                    const mine = try s.hidden(self) orelse return error.GapClosureInfo;
                    try s.enclosed(self);
                    var args = mine;
                    if (s.needs == null) {
                        const group = try s.universal();
                        for (mine) |arg| try s.both(try s.free(arg.term()), group);
                    } else {
                        s.own_hidden = .{ .start = s.rigid.items.len, .len = mine.len };
                        const own_args = try s.a.alloc(Arg, mine.len);
                        for (mine, own_args) |arg, *own_arg| {
                            const own_node = try s.universal();
                            try s.both(try s.free(arg.term()), own_node);
                            own_arg.* = .of(.region, try s.term(own_node));
                        }
                        args = own_args;
                    }
                    // Its lifetimes are the rigid nodes themselves: what is known, is known of those.
                    switch (self) {
                        inline .closure, .coroutine, .coroutine_closure => |*v| {
                            const all_args = s.ts.items(v.args);
                            v.args = try solve.concat(s.ts, all_args[0 .. all_args.len - mine.len], args);
                        },
                        else => return error.GapClosureInfo,
                    }
                    // A captured value has a well-formed type, whatever else the body around knows of it.
                    try s.implied(try s.captured(try s.ts.make(self)), 0);
                    if (s.coroutine != null) {
                        for (s.ts.items(try s.captured(whole)), s.ts.items(s.ts.get(params[0]).tuple.elems)) |x, y| {
                            try s.equate(x.term(), y.term());
                        }
                        // Each resume brings its own argument.
                        for (params[1..]) |t| try s.distinct(t);
                        const terms = s.ts.items(try s.land(try s.signed(whole, .no_args), .fresh));
                        s.yielded = terms[1].term();
                        s.out = .returned;
                        return s.sub(ret, terms[0].term());
                    }
                    const late = try s.boundRegions((try s.q.callable(owner)).signature.regions, .universal);
                    const tys = s.ts.items(try s.signed(try s.ts.make(self), try s.ts.list(late)));
                    if (tys.len != params.len) return error.GapRegionSignature;
                    for (tys[0 .. tys.len - 1], params[1..]) |x, y| {
                        const wanted = try s.land(x.term(), .universal);
                        // Whoever calls the closure proves that what it passes is well formed.
                        try s.implied(wanted, 0);
                        try s.equate(wanted, y);
                    }
                    const wanted = try s.land(tys[tys.len - 1].term(), .fresh);
                    try s.implied(wanted, 0);
                    s.out = .returned;
                    try s.sub(ret, wanted);
                },
                // `const { .. }`: its result has no written type, so the value has to be right for all
                // lifetimes, and each use picks some. Else it has to be right for `'static`.
                .anon_const => {
                    s.out = .returned;
                    if (try s.quiet(ret)) return;
                    const before = s.guess;
                    defer s.guess = before;
                    s.guess = true;
                    const wanted = try s.declared(try s.q.typeOf(owner), if (s.b.eternal) .eternal else .universal);
                    try s.implied(wanted, 0);
                    try s.sub(ret, wanted);
                },
                else => {
                    s.out = .returned;
                    if (try s.quiet(ret)) return;
                    try s.sub(ret, try s.declared(try s.q.typeOf(owner), .unknown));
                },
            }
        }

        /// `&'b Self::Item` says what outlives `'b` with nodes of the impl that gives the item. Until the
        /// body adds its own constraints, a node that is equal to a rigid one can be no other lifetime.
        fn settle(s: *S) !void {
            var rigid: AutoHashMapUnmanaged(Node, void) = .empty;
            for (s.rigid.items) |r| try rigid.put(s.a, r.node, {});
            try rigid.put(s.a, static, {});
            var ends: std.AutoArrayHashMapUnmanaged(Node, void) = .empty;
            for (s.known.items) |e| for ([_]Node{ e.from, e.to }) |n| if (!rigid.contains(n)) try ends.put(s.a, n, {});
            if (ends.count() == 0) return;
            var edges: AutoHashMapUnmanaged([2]Node, void) = .empty;
            var next: AutoHashMapUnmanaged(Node, ArrayList(Node)) = .empty;
            for (s.hard.items) |e| {
                if (!e.guess and e.from != unknown and e.to != unknown) {
                    if ((try edges.getOrPut(s.a, .{ e.from, e.to })).found_existing or
                        !edges.contains(.{ e.to, e.from }))
                    {
                        continue;
                    }
                    for ([_][2]Node{ .{ e.from, e.to }, .{ e.to, e.from } }) |pair| {
                        const slot = try next.getOrPutValue(s.a, pair[0], .empty);
                        try slot.value_ptr.append(s.a, pair[1]);
                    }
                }
            }
            var is: AutoHashMapUnmanaged(Node, Node) = .empty;
            var queue: ArrayList(Node) = .empty;
            for (0..s.rigid.items.len + 1) |r| {
                const first = if (r == s.rigid.items.len) static else s.rigid.items[r].node;
                queue.clearRetainingCapacity();
                try queue.append(s.a, first);
                var i: usize = 0;
                while (i < queue.items.len) : (i += 1) {
                    const list = next.get(queue.items[i]) orelse continue;
                    for (list.items) |n| {
                        if (rigid.contains(n)) continue;
                        const slot = try is.getOrPut(s.a, n);
                        if (slot.found_existing) continue;
                        slot.value_ptr.* = first;
                        try queue.append(s.a, n);
                    }
                }
            }
            for (s.known.items) |*e| {
                e.from = is.get(e.from) orelse e.from;
                e.to = is.get(e.to) orelse e.to;
            }
        }

        /// Each position has a lifetime that nothing is known about.
        fn distinct(s: *S, t: T) !void {
            for (try s.all(t)) |p| try s.both(p.node, try s.universal());
        }

        fn declared(s: *S, t: T, erased: Erased) !T {
            return s.land(try s.unbound(t), erased);
        }

        fn unbound(s: *S, t: T) !T {
            const inner = try fold.open(s.ts, try fold.subst(s.ts, t, s.generic), s.late);
            if (s.ts.flags(inner).outer == 0) return inner;
            // What the body left out in more than one place.
            const left = try s.a.alloc(Arg, try @import("../../types/holes.zig").count(s.ts, inner));
            for (left) |*arg| arg.* = .of(.region, try s.fresh());
            return fold.open(s.ts, inner, try s.ts.list(left));
        }

        /// As `declared`, for a type that the body writes. What a projection is made of has to be well formed too, and
        /// its value does not show it.
        fn said(s: *S, t: T) !T {
            const inner = try s.unbound(t);
            try s.inside(inner);
            return s.land(inner, .fresh);
        }

        /// The arguments of each projection in `t` are well formed. Its value does not show them.
        fn inside(s: *S, t: T) !void {
            var w: Projected = .{ .s = s };
            _ = try w.visit(t);
        }

        /// Whether the signature of `def` has a projection of more than a parameter.
        fn partial(s: *S, def: Def, sig: T) !bool {
            if (!s.ts.flags(sig).has_alias) return false;
            const known = try s.partials.getOrPut(s.a, def);
            if (!known.found_existing) {
                var w: struct {
                    ts: ty.Types,
                    inside: bool = false,
                    found: bool = false,

                    pub fn visit(w: *@This(), t: T) anyerror!T {
                        if (w.found or !w.inside and !w.ts.flags(t).has_alias) return t;
                        const kind = w.ts.tag(t);
                        if (w.inside) switch (kind) {
                            .ref, .adt, .dynamic => w.found = true,
                            else => {},
                        };
                        const outer = w.inside;
                        defer w.inside = outer;
                        w.inside = outer or kind == .alias;
                        return fold.mapChildren(w.ts, t, w);
                    }
                } = .{ .ts = s.ts };
                _ = try w.visit(sig);
                known.value_ptr.* = w.found;
            }
            return known.value_ptr.*;
        }

        const Projected = struct {
            s: *S,

            pub fn visit(w: *Projected, t: T) anyerror!T {
                const s = w.s;
                if (!s.ts.flags(t).has_alias) return t;
                const k = s.ts.get(t);
                if (k == .alias and k.alias.kind == .projection and s.ts.flags(t).outer == 0) {
                    const args = try s.land(k.alias.args, .fresh);
                    try s.formed(args, 0);
                    try s.bounded(k.alias.def, args);
                }
                return fold.mapChildren(s.ts, t, w);
            }
        };

        /// New nodes for the locals and borrows of `b`.
        fn enter(s: *S) !void {
            s.locals = try s.a.alloc(T, s.b.locals.len);
            for (s.b.locals, s.locals) |l, *t| t.* = try s.land(l.ty, .fresh);
            s.borrows = try s.a.alloc(?Node, s.b.statements.len);
            @memset(s.borrows, null);
        }

        fn walk(s: *S) !void {
            const sizes = s.q.lang(.sized);
            var owed: IdMap(T, void) = .empty;
            for (s.locals, s.b.locals) |t, l| {
                try s.sized(t, 0);
                // Its well-formedness gives the lifetimes that the projections in its fields ask for. What is paid
                // names no lifetime, so two locals of one type pay the same.
                if (s.paid != null and !(try owed.getOrPut(s.a, l.ty)).found_existing) {
                    if (sizes) |tr| try s.pay(try s.ts.traitGoal(tr, try s.ts.list(&.{.of(.ty, t)})));
                }
            }
            for (s.b.blocks) |block| {
                const r = block.statements;
                for (s.b.statements[r.start..][0..r.len], r.start..) |st, at| {
                    s.at = s.b.statement_origins[at];
                    switch (st) {
                        .assign => |v| try s.assign(at, v.place, v.value),
                        .copy_nonoverlapping => |v| {
                            const from = s.ts.get(try s.operand(v.from));
                            const to = s.ts.get(try s.operand(v.to));
                            if (from != .ptr or to != .ptr) return error.GapCopyType;
                            try s.equate(from.ptr.ty, to.ptr.ty);
                        },
                        .ascribe => |v| {
                            const way: Way = switch (v.variance) {
                                .invariant => .exact,
                                .covariant => .co,
                                .contravariant => .contra,
                            };
                            switch (v.to) {
                                .annotation => |i| try s.ascribe(v.place, s.b.annotations[i], way),
                                .value => |x| try s.relate(try s.place(v.place), try s.operand(x), way, 0),
                            }
                        },
                        .storage_live, .storage_dead, .assume, .set_discriminant, .fake_read, .mention => {},
                    }
                }
                s.at = block.origin;
                switch (block.terminator) {
                    .call => |v| try s.call(v.callee, s.b.operands[v.args.start..][0..v.args.len], v.dest),
                    .tail_call => |v| try s.call(v.callee, s.b.operands[v.args.start..][0..v.args.len], .of(.ret)),
                    .yield => |v| {
                        try s.sub(try s.operand(v.value), s.yielded);
                        // Each resume passes the type that the first entry got.
                        const into = try s.place(v.resume_arg);
                        const first = s.locals[s.b.args];
                        if (s.b.args != 0 and try s.erase(into) == try s.erase(first)) {
                            try s.equate(first, into);
                        } else {
                            try s.lose(&.{into});
                        }
                    },
                    // The assembler sees pointers only.
                    .switch_int => |v| if (v.value == .constant) {
                        _ = try s.operand(v.value);
                    },
                    .goto,
                    .return_,
                    .unwind_resume,
                    .unwind_terminate,
                    .unreachable_,
                    .canceled,
                    .assert,
                    .drop,
                    .false_edge,
                    .false_unwind,
                    => {},
                }
            }
        }

        pub fn run(s: *S) !void {
            _ = try s.node();
            _ = try s.universal();
            // A projection in a local's type needs the bounds.
            try s.bounds();
            s.shared = s.rigid.items.len;
            try s.enter();
            try s.signature();
            s.out = .hard;
            try s.walk();
            try s.decide();
        }
    };
}
