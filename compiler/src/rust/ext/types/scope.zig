//! `with W { f(x) }` calls `f` with `T via W` in place of T. Each goal raised
//! inside the block is proven once more as if W's impls replaced T's: the
//! types that lead to one are wrapped where a value of them converts, and a
//! goal that still rests on T's own impl after inference is a fault.
const std = @import("std");
const ty = @import("../../types/ty.zig");
const fold = @import("../../types/fold.zig");
const ids = @import("../../ids.zig");
const h = @import("../../body/hir.zig");
const query = @import("../../items/query.zig");
const solver = @import("../../types/solve/root.zig");
const eq = @import("../../types/relate.zig").eq;
const witness = @import("witness.zig");
const calls = @import("../../body/check/calls.zig");
const Def = ids.Def;
const T = ty.Term;
const E = h.Expr;

pub const Frame = struct { parent: ?*const Frame, with: *const h.With };

pub const State = struct {
    now: ?*const Frame = null,
    /// A goal names the expression that raised it; that fixes its scope.
    at: std.AutoHashMapUnmanaged(E, *const Frame) = .empty,
    goals: std.ArrayList(struct { at: E, frame: *const Frame, pred: T }) = .empty,
    chosen: bool = false,

    pub fn record(s: *State, a: std.mem.Allocator, goal: calls.Goal) !void {
        if (s.at.get(goal.at)) |f| try s.goals.append(a, .{ .at = goal.at, .frame = f, .pred = goal.pred });
    }
};

/// A solver that holds one bypasses its caches, so no replaced impl stays hidden.
pub const Trace = struct {
    a: std.mem.Allocator,
    frame: *const Frame,
    /// Types whose impls a witness replaced on the way to the last proof.
    found: std.ArrayList(struct { ty: T, witness: Def }) = .empty,

    /// The type to prove `tr` of instead, when a witness in scope covers it.
    pub fn replace(t: *Trace, s: anytype, tr: Def, subject: T) anyerror!?T {
        const q = s.q;
        if (q.kind(tr) != .trait) return null;
        const self = s.table.shallow(subject);
        const kind = s.ts.get(self);
        if (kind == .infer) return null;
        if (kind == .via and try witness.source(q, t.a, tr, kind.via.witness) == .witness) return null;
        const bare = try s.table.resolve(if (kind == .via) kind.via.ty else self);
        var over = try witness.above(q, t.a, tr);
        defer over.deinit(t.a);
        var frame: ?*const Frame = t.frame;
        while (frame) |f| : (frame = f.parent) for (f.with.witnesses) |w| for (witness.group(q, w)) |d| {
            if (!over.contains((try q.impl(d)).trait.?.def)) continue;
            const snap = s.table.snapshot();
            defer s.table.rollback(snap);
            if (!try eq(s.table, (try header(q, s.table, d)).self, bare)) continue;
            try t.found.append(t.a, .{ .ty = try s.table.resolve(self), .witness = w });
            // A type takes one witness. `finish` reports the second.
            return if (kind == .via) null else try s.ts.make(.{ .via = .{ .ty = self, .witness = w } });
        };
        return null;
    }

    /// `x` with each replaced type wrapped, where a value of it converts.
    fn wrap(t: *const Trace, c: anytype, e: E, x: T) anyerror!T {
        const Walk = struct {
            c: @TypeOf(c),
            e: E,
            t: *const Trace,

            pub fn visit(w: @This(), v: T) anyerror!T {
                const ts = w.c.ts;
                if (ts.tag(v) == .via) return v;
                var out: ?T = null;
                for (w.t.found.items) |hit| if (hit.ty == v and !v.isLocal()) {
                    const via = try ts.make(.{ .via = .{ .ty = v, .witness = hit.witness } });
                    if (out) |old| if (old != via) return w.c.fault(w.e, .ambiguous_witness, old, via);
                    out = via;
                };
                return out orelse switch (ts.tag(v)) {
                    .ref, .ptr, .slice, .array, .tuple, .list => fold.mapChildren(ts, v, w),
                    else => v,
                };
            }
        };
        const v = try c.table.resolve(x);
        return if (t.found.items.len == 0) v else Walk.visit(.{ .c = c, .e = e, .t = t }, v);
    }
};

/// The header of `d` with fresh arguments. Call it inside a snapshot.
fn header(q: anytype, table: anytype, d: Def) !struct { self: T, args: T } {
    const ts = table.ts;
    const g = try q.generics(d);
    const args = try table.a.alloc(ty.Arg, g.count());
    defer table.a.free(args);
    for (args, 0..) |*arg, i| {
        const sort = g.at(@intCast(i)).sort;
        arg.* = .of(sort, if (sort == .region) .re_erased else try table.fresh(sort, .general));
    }
    const list = try ts.list(args);
    const imp = try q.impl(d);
    return .{ .self = try fold.erase(ts, try fold.subst(ts, imp.self, list)), .args = try fold.erase(ts, try fold.subst(ts, imp.trait.?.args, list)) };
}

pub fn supported(comptime C: type) bool {
    const Body = @typeInfo(C).pointer.child;
    return @hasField(Body, "scopes") and witness.known(@FieldType(Body, "q"));
}

/// The innermost scope around the expression being checked that chooses an impl.
fn active(c: anytype) ?*const Frame {
    if (comptime !supported(@TypeOf(c))) return null;
    var f = c.scopes.now;
    while (f) |x| : (f = x.parent) if (x.with.witnesses.len != 0) return x;
    return null;
}

/// Syntax reaches the other language traits without a goal for each use.
fn watched(q: anytype, tr: Def) bool {
    return switch (q.langOf(tr) orelse return true) {
        .add, .sub, .mul, .div, .rem, .bitand, .bitor, .bitxor, .shl, .shr, .neg, .not => true,
        .add_assign, .sub_assign, .mul_assign, .div_assign, .rem_assign, .bitand_assign, .bitor_assign, .bitxor_assign, .shl_assign, .shr_assign => true,
        .eq, .partial_ord, .clone => true,
        else => false,
    };
}

pub fn enter(c: anytype, e: E, with: *const h.With) !void {
    if (comptime !supported(@TypeOf(c))) return error.ScopeFacts;
    for (with.witnesses, 0..) |w, i| {
        if (!witness.named(c.q, w)) return c.fault(e, .not_a_witness, .err, .err);
        for (witness.group(c.q, w)) |d| {
            const tr = (try c.q.impl(d)).trait.?.def;
            if (!watched(c.q, tr)) return error.GapScopedSyntaxTrait;
            for (with.witnesses[0..i]) |v| for (witness.group(c.q, v)) |o| {
                if ((try c.q.impl(o)).trait.?.def != tr) continue;
                const snap = c.table.snapshot();
                defer c.table.rollback(snap);
                const x = try header(c.q, &c.table, d);
                if (!try eq(&c.table, x.args, (try header(c.q, &c.table, o)).args)) continue;
                return c.fault(e, .ambiguous_witness, try c.ts.make(.{ .via = .{ .ty = x.self, .witness = v } }), try c.ts.make(.{ .via = .{ .ty = x.self, .witness = w } }));
            };
        }
    }
    const f = try c.a.create(Frame);
    f.* = .{ .parent = c.scopes.now, .with = with };
    c.scopes.now = f;
    c.scopes.chosen = c.scopes.chosen or with.witnesses.len != 0;
}

pub fn leave(c: anytype) void {
    if (comptime supported(@TypeOf(c))) c.scopes.now = c.scopes.now.?.parent;
}

fn prove(c: anytype, t: *Trace, pred: T) !solver.Status {
    var goal = try c.table.resolve(pred);
    var k = c.ts.get(goal);
    if (k != .is_trait and k != .is_projection) return .yes;
    if (k == .is_trait and k.is_trait.constness == .maybe) {
        k.is_trait.constness = .not;
        goal = try c.ts.make(k);
    }
    const snap = c.table.snapshot();
    defer c.table.rollback(snap);
    var s = solver.Solver(@TypeOf(c.q)).init(c.q, &c.table, c.cache, try calls.environment(c));
    s.trace = t;
    const r = try @import("../../body/check/closure.zig").prove(c, &s, goal) orelse try calls.proveGoal(c, &s, goal);
    return if (r.status == .overflow) error.ObligationOverflow else r.status;
}

fn traitGoal(c: anytype, tr: Def, args: T) !T {
    const n = (try c.q.generics(tr)).count();
    return c.ts.make(.{ .is_trait = .{ .trait = tr, .args = try c.ts.list(c.ts.items(args)[0..n]), .regions = 0, .constness = .not, .polarity = .positive } });
}

/// Whether a trait goal can hold in this scope. Null: no witness is in scope.
pub fn mayApply(c: anytype, pred: T) !?bool {
    if (comptime !supported(@TypeOf(c))) return null;
    var t: Trace = .{ .a = c.a, .frame = active(c) orelse return null };
    return try prove(c, &t, pred) != .no;
}

/// Whether a witness gives a primitive operand its operator. If not yet, the
/// goal is kept for `finish`, as the built-in operator raises none.
pub fn overrides(c: anytype, e: E, tr: ?Def, operands: []const T) !bool {
    if (comptime !supported(@TypeOf(c))) return false;
    const f = active(c) orelse return false;
    var args: [2]ty.Arg = undefined;
    for (operands, args[0..operands.len]) |x, *arg| arg.* = .of(.ty, x);
    const pred = try traitGoal(c, tr orelse return false, try c.ts.list(args[0..operands.len]));
    var t: Trace = .{ .a = c.a, .frame = f };
    // Without impls for primitives in the crate, the goal itself can fail.
    _ = try prove(c, &t, pred);
    if (t.found.items.len != 0) return true;
    try c.scopes.goals.append(c.a, .{ .at = e, .frame = f, .pred = pred });
    return false;
}

/// The arguments of `item` as its bounds, its parent's and `tr` see them here.
pub fn arguments(c: anytype, e: E, tr: ?Def, parent: Def, item: Def, args: T) !T {
    if (comptime !supported(@TypeOf(c))) return args;
    var t: Trace = .{ .a = c.a, .frame = active(c) orelse return args };
    if (tr) |d| _ = try prove(c, &t, try traitGoal(c, d, args));
    for ([_]Def{ parent, item }) |owner| for (try c.q.predicates(owner)) |pred| {
        _ = try prove(c, &t, try fold.eraseFree(c.ts, try fold.subst(c.ts, pred, args)));
    };
    return if (t.found.items.len == 0) args else t.wrap(c, e, args);
}

/// Converts the value at `e`, whose type is `from`, to the one its item takes here.
pub fn receive(c: anytype, e: E, from: T, to: T) !void {
    if (!try eq(&c.table, try witness.free(c.ts, try c.table.resolve(from)), try witness.free(c.ts, try c.table.resolve(to))))
        return c.fault(e, .mismatched_types, from, to);
    try c.adjust(e, .witness, to);
}

/// What the variable `v` stands for once the value at `e` gives it the type `t`.
fn settle(c: anytype, e: E, v: T, t: T) !T {
    const value = try c.table.resolve(t);
    if (value.isLocal()) return value;
    var hits: Trace = .{ .a = c.a, .frame = undefined };
    // A variable that joined another one left its goals under the old name.
    if (c.table.level == 0) try c.waits.refill(c);
    {
        const root = c.table.root(v) orelse return value;
        const snap = c.table.snapshot();
        defer c.table.rollback(snap);
        var goals: std.ArrayList(calls.Goal) = .empty;
        defer goals.deinit(c.a);
        try goals.appendSlice(c.a, c.pending.items);
        for (c.waits.ready.items) |i| if (c.waits.slots.items[i].state == .ready) try goals.append(c.a, c.waits.slots.items[i].goal);
        var it = c.waits.on(root);
        while (it.next()) |g| try goals.append(c.a, g);
        const old = try c.a.alloc(T, goals.items.len);
        for (goals.items, old) |g, *x| x.* = try c.table.resolve(g.pred);
        if (!try eq(&c.table, v, value)) return value;
        for (goals.items, old) |g, x| {
            hits.frame = c.scopes.at.get(g.at) orelse continue;
            if (try c.table.resolve(g.pred) != x) _ = try prove(c, &hits, g.pred);
        }
    }
    return hits.wrap(c, e, value);
}

/// A value of type `from` is about to become a `to`: gives the variables on
/// either side the types that this scope makes of the other's.
pub fn meet(c: anytype, e: E, from: T, to: T) anyerror!void {
    if (comptime !supported(@TypeOf(c))) return;
    if (active(c) == null) return;
    const a = c.table.shallow(from);
    const b = c.table.shallow(to);
    if (a == b) return;
    const x = c.ts.get(a);
    const y = c.ts.get(b);
    if (x == .infer or y == .infer) {
        const v = if (y == .infer) b else a;
        const t = if (y == .infer) a else b;
        const wrapped = try settle(c, e, v, t);
        if (c.ts.flags(wrapped).has_via) _ = try eq(&c.table, v, wrapped);
        return;
    }
    if (x == .tuple and y == .tuple) {
        const ls = c.ts.items(x.tuple.elems);
        const rs = c.ts.items(y.tuple.elems);
        if (ls.len == rs.len) for (ls, rs) |i, j| try meet(c, e, i.term(), j.term());
        return;
    }
    if (pointee(x)) |l| if (pointee(y)) |r| return meet(c, e, l, r);
    if (element(x)) |l| if (element(y)) |r| return meet(c, e, l, r);
}

fn pointee(k: anytype) ?T {
    return switch (k) {
        inline .ref, .ptr => |p| p.ty,
        else => null,
    };
}

fn element(k: anytype) ?T {
    return switch (k) {
        inline .slice, .array => |p| p.elem,
        else => null,
    };
}

/// Every goal is settled: none may rest on an impl that its scope replaces.
pub fn finish(c: anytype) !void {
    if (comptime !supported(@TypeOf(c))) return;
    if (!c.scopes.chosen) return;
    for (c.scopes.goals.items) |g| {
        var t: Trace = .{ .a = c.a, .frame = g.frame };
        const status = try prove(c, &t, g.pred);
        if (t.found.items.len != 0) {
            const hit = t.found.items[0];
            const bare = if (c.ts.tag(hit.ty) == .via) c.ts.get(hit.ty).via.ty else hit.ty;
            return c.fault(g.at, .witness_unreached, g.pred, try c.ts.make(.{ .via = .{ .ty = bare, .witness = hit.witness } }));
        }
        // The witness replaces only part of what the goal rests on.
        if (status != .yes) return c.fault(g.at, .witness_unreached, g.pred, .err);
    }
    // Nothing written would tell a caller of this choice.
    for (c.hidden.items) |x| if (c.ts.flags(try c.table.resolve(x.ty)).has_via) return c.fault(c.b.value, .witness_escapes, x.ty, .err);
}

test "rust.ext_types a with scope replaces an impl everywhere or refuses" {
    const check = @import("../../types/solve/source_test.zig").checkIn;
    const constant = " trait K{const N:u8;} impl K for S{const N:u8=1;} impl V:K for S{const N:u8=2;}";
    const list = " impl<X:Ord> Set<X>{fn new()->Set<X>{loop{}} fn put(&mut self,x:X){}}";
    const Case = struct { []const u8, ?@import("../../body/typed.zig").Code };
    for ([_]Case{
        .{ "fn f(x:S){with W{need(&x)}}", null },
        .{ "fn f(x:S)->O{with W{x.cmp(&x)}}", null },
        .{ "fn f(x:S)->O{with W{x.cmp(&S)}}", null },
        // Only W has the impl.
        .{ "fn f(x:P){need(&x)}", .unsatisfied_bound },
        .{ "fn f(x:P){with Q{need(&x)}}", null },
        .{ "fn f(x:P)->O{with Q{x.cmp(&x)}}", null },
        // An untouched type keeps its impl.
        .{ "fn f(x:R){with W{need(&x)}}", null },
        .{ "fn f<X:Ord>(x:X){with W{need(&x)}}", null },
        // Two impls for one trait and type name no choice, in either order.
        .{ "fn f(x:S){with W,V{need(&x)}}", .ambiguous_witness },
        .{ "fn f(x:S){with V,W{need(&x)}}", .ambiguous_witness },
        .{ "fn f(x:S,y:P){with W,Q{need(&x); need(&y)}}", null },
        .{ "fn f(x:S){with W{with V{need(&x)}}}", null },
        .{ "fn f(x:S){with S{need(&x)}}", .not_a_witness },
        // A container built outside holds T's order.
        .{ "fn f(x:&Set<S>){with W{all(x)}} fn all<X:Ord>(_:&Set<X>){}", .witness_unreached },
        .{ "fn f(x:S)->Set<S>{with W{make(x)}} fn make<X:Ord>(x:X)->Set<X>{Set(x)}", .witness_unreached },
        .{ "fn f(x:S)->Set<S via W>{with W{make(x)}} fn make<X:Ord>(x:X)->Set<X>{Set(x)}", null },
        .{ "fn f(x:S){with W{need::<S>(&x)}}", .witness_unreached },
        // The impl for Set<S> rests on S's.
        .{ "fn f(x:Set<S>){with W{low(&x)}} trait Low{} impl<X:Ord> Low for Set<X>{} fn low<X:Low>(_:&X){}", .witness_unreached },
        .{ "fn f(x:S via V){with W{need(&x)}}", null },
        .{ "fn f(x:S)->Set<S via W>{with W{let mut s=Set::new(); s.put(x); s}}" ++ list, null },
        .{ "fn f(x:S)->Set<S>{with W{let mut s=Set::new(); s.put(x); s}}" ++ list, .mismatched_types },
        .{ "fn f(s:&mut Set<S>,x:S){with W{s.put(x)}}" ++ list, .mismatched_types },
        .{ "fn f(x:S){with W{let g=|y:&S|need(y); g(&x)}}", null },
        .{ "fn f(x:S){with W{let g=need; g(&x)}}", null },
        .{ "fn f(x:S){with W{let g:fn(&S)=need; g(&x)}}", .witness_unreached },
        // An object, a constant and a path each pick an impl without a call.
        .{ "fn f(x:S){with V{let y:&dyn Show=&x;}} impl Show for S{fn show(&self){}} impl V:Show for S{fn show(&self){}} #[lang=\"unsize\"] trait Unsize<X:?Sized>{} #[lang=\"coerce_unsized\"] trait CoerceUnsized<X>{}", .witness_unreached },
        .{ "fn f()->u8{with V{S::N}}" ++ constant, null },
        .{ "fn f()->u8{with V{<S as K>::N}}" ++ constant, .witness_unreached },
        .{ "fn f(x:S)->O{with W{Ord::cmp(&x,&x)}}", null },
        .{ "fn f(x:S)->O{with W{S::cmp(&x,&x)}}", null },
        .{ "fn f(x:S)->O{with W{<S as Ord>::cmp(&x,&x)}}", .witness_unreached },
        // The choice ends with the scope.
        .{ "fn f(x:S){with W{need(&x)}; need(&x)}", null },
        .{ "fn f(x:S)->impl Ord{with W{keep(x)}} fn keep<X:Ord>(x:X)->X{x}", .witness_escapes },
    }) |case| {
        errdefer std.debug.print("{s}\n", .{case[0]});
        var buf: [4096]u8 = undefined;
        try std.testing.expectEqual(case[1], try check(.blaze, try std.fmt.bufPrint(&buf, "{s}{s}{s}", .{
            case[0], witness.core,
            " impl V:Eq for S{fn same(&self,o:&S)->bool{false}} impl V:Ord for S{fn cmp(&self,o:&S)->O{O::L}} struct P; struct R;" ++
                " impl Q:Eq for P{fn same(&self,o:&P)->bool{true}} impl Q:Ord for P{fn cmp(&self,o:&P)->O{O::L}}" ++
                " impl Eq for R{fn same(&self,o:&R)->bool{true}} impl Ord for R{fn cmp(&self,o:&R)->O{O::L}}",
        })));
    }
}

test "rust.ext_types a with scope runs the impl it names" {
    const run = @import("../../code/dispatch.zig").expectSourceIn;
    const equal = " #[lang=\"eq\"] trait Same<R>{fn eq(&self,o:&R)->bool; fn ne(&self,o:&R)->bool;} impl Same<S> for S{fn eq(&self,o:&S)->bool{self.0==o.0} fn ne(&self,o:&S)->bool{self.0!=o.0}}" ++
        " impl Always:Same<S> for S{fn eq(&self,o:&S)->bool{true} fn ne(&self,o:&S)->bool{false}} fn same<X:Same<X>>(a:&X,b:&X)->i32{if a.eq(b) {1} else {2}}";
    const add = " #[lang=\"add\"] trait Add<R>{type Output; fn add(self,r:R)->Self::Output;} impl Plus:Add<S> for S{type Output=S; fn add(self,r:S)->S{S(r.0)}}" ++
        " impl Wrap:Add<i32> for i32{type Output=i32; fn add(self,r:i32)->i32{9}}";
    for ([_]struct { []const u8, i32 }{
        .{ "fn f()->i32{let x=S(2); call(&x)}", 1 },
        .{ "fn f()->i32{let x=S(2); with W{call(&x)}}", 2 },
        .{ "fn f()->i32{let x=S(2); with W{deep(&x)}}", 2 },
        .{ "fn f()->i32{let x=S(2); with W{x.rank()}}", 2 },
        .{ "fn f()->i32{let x=S(2); with W{with V{call(&x)}}}", 3 },
        .{ "fn f()->i32{let x=S(2); let a=with W{call(&x)}; call(&x)}", 1 },
        .{ "fn f()->i32{with W{own(S(7))}}", 7 },
        .{ "fn f()->i32{let x=S(6); with W{show(&x)}}", 6 },
        .{ "fn f()->i32{let x=8i32; with N{call(&x)}}", 8 },
        .{ "fn f()->i32{let x=S(5); with W{S::rank(&x)}}", 5 },
        .{ "fn f()->i32{let x=S(5); with W{Rank::rank(&x)}}", 5 },
        .{ "fn f()->i32{with V{S::N}} trait K{const N:i32;} impl K for S{const N:i32=1;} impl V:K for S{const N:i32=2;}", 2 },
        .{ "fn f()->i32{let x=S(5); with W{let g=|y:&S|y.rank(); g(&x)}}", 5 },
        .{ "fn f()->i32{let a=S(4); let b=S(5); if a==b {1} else {2}}" ++ equal, 2 },
        .{ "fn f()->i32{let a=S(4); let b=S(5); with Always{if a==b {1} else {2}}}" ++ equal, 1 },
        .{ "fn f()->i32{let a=S(4); let b=S(5); with Always{same(&a,&b)}}" ++ equal, 1 },
        .{ "fn f()->i32{let x=S(2); with Plus{(x+S(3)).0}}" ++ add, 3 },
        .{ "fn f()->i32{let x=2; with Wrap{x+3i32}}" ++ add, 9 },
    }) |case| {
        errdefer std.debug.print("{s}\n", .{case[0]});
        var buf: [4096]u8 = undefined;
        try run(.blaze, try std.fmt.bufPrint(&buf, "{s}{s}", .{ case[0], witness.native }), case[1]);
    }
}
