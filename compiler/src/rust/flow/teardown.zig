//! `#[blaze::drop_with]`: a linear value ended by a binding in scope.
//! The builder names the binding at each potential drop. Initialization keeps
//! only the drops where the value can still be owed, so a value that ended
//! by hand never counts as a use of its context.
const std = @import("std");
const IdMap = @import("../map.zig").Map;
const ids = @import("../ids.zig");
const query = @import("../types/query.zig");
const g = @import("graph.zig");
const ty = @import("../types/ty.zig");
const Ty = ty.Ty;
const Def = ids.Def;
const A = std.mem.Allocator;
const Shapes = @import("check/shapes.zig").Shapes;

/// How one binding type provides the context of one value type.
const Way = struct { callee: ?Ty = null, context: Ty, by: ?g.BorrowKind, deref: bool, linked: bool = false };
const Key = struct { value: Ty, binding: Ty };
/// Null when the same binding provides two contexts.
pub const Ways = IdMap(Key, ?Way);

/// Each type with an impl meets each distinct binding type of the body once.
pub fn collect(solver: anytype, behavior: anytype, held: anytype, bindings: []const Ty, ends: *IdMap(Ty, void)) !Ways {
    const q = solver.q;
    const ts = solver.ts;
    const a = solver.table.a;
    var out: Ways = .empty;
    const tr = q.lang(.drop_with) orelse return out;
    var method: ?Def = null;
    // Only `local` and `place` read the body.
    var shapes: Shapes = .{ .a = a, .ts = ts, .b = undefined };
    var it = behavior.iterator();
    while (it.next()) |entry| {
        const value = entry.key_ptr.*;
        if (ts.tag(value) != .adt) continue;
        const id = held.find(value) orelse continue;
        if (!held.nodes.items[id].bits().linear) continue;
        var impls = q.implsOf(solver.table.home, tr, query.SelfKey.of(ts, value));
        if (impls.next() == null) continue;
        try ends.put(a, value, {});
        for (bindings) |binding| {
            const f = ts.flags(binding);
            if (f.has_alias or f.has_err or f.has_infer) continue;
            const slot = try out.getOrPut(a, .{ .value = value, .binding = binding });
            if (slot.found_existing) continue;
            var ways: [3]Way = undefined;
            var n: usize = 0;
            const target = ts.get(binding);
            const place = if (target == .ref) target.ref.ty else binding;
            if (behavior.get(binding) == .copy) {
                ways[n] = .{ .context = binding, .by = null, .deref = false };
                n += 1;
            }
            if (target != .ref or target.ref.mutability == .mut) for ([_]ty.Mutability{ .not, .mut }) |m| {
                const context = try ts.make(.{ .ref = .{ .region = .re_erased, .mutability = m, .ty = place } });
                ways[n] = .{ .context = context, .by = if (m == .mut) .mutable else .shared, .deref = target == .ref };
                n += 1;
            };
            var found: ?Way = null;
            var several = false;
            for (ways[0..n]) |*way| {
                const args = try ts.list(&.{ .of(.ty, value), .of(.ty, way.context) });
                const chosen = try solver.selectImpl(tr, args) orelse continue;
                const implementation = try q.impl(chosen.def);
                const header = implementation.trait.?;
                // An erased context matches `&'static C`, which no binding is known to hold.
                const wanted = ts.get(ts.items(header.args)[1].term());
                if (wanted == .ref and ts.tag(wanted.ref.region) == .re_static) continue;
                if (method == null) {
                    const items = (try q.trait(tr)).items;
                    if (items.len != 1 or q.kind(items[0]) != .assoc_fn) return error.GapTeardownTrait;
                    const tys = ts.items(ts.get((try q.signature(items[0])).sig).sig.tys);
                    if (tys.len != 3 or tys[2].term() != Ty.unit) return error.GapTeardownTrait;
                    method = items[0];
                }
                if (behavior.get(value) != .copy and !try branded(&shapes, solver, chosen.def, implementation, value, way)) {
                    way.callee = try ts.make(.{ .fn_def = .{ .def = method.?, .args = args } });
                }
                if (found != null) several = true;
                found = way.*;
            }
            if (found == null) _ = out.remove(.{ .value = value, .binding = binding }) else slot.value_ptr.* = if (several) null else found;
        }
    }
    return out;
}

/// Keep the candidate even if we cannot generate its call. Only initialization
/// knows whether a value still needs it on a normal or unwinding path.
fn branded(shapes: *Shapes, solver: anytype, impl_def: Def, implementation: *const query.Impl, value: Ty, way: *Way) !bool {
    const ts = shapes.ts;
    const q = solver.q;
    const context = way.context;
    // A shared reference already in scope passes through unchanged.
    // The region checker relates its actual lifetimes to the owner.
    const actual_context = ts.get(context);
    if (way.by == null and actual_context == .ref and actual_context.ref.mutability == .not and try shapes.holds(actual_context.ref.ty)) {
        way.linked = true;
        return false;
    }
    const header = implementation.trait.?;
    const head = ts.items(header.args);
    const predicates = try q.predicates(impl_def);
    const inner = if (ts.tag(context) == .ref) ts.get(context).ref.ty else context;
    const wanted = ts.get(head[1].term());
    if (!try shapes.holds(inner)) {
        for (predicates) |p| if (ts.flags(p).has_region) return true;
        if (try shapes.holds(value) or ts.flags(head[0].term()).has_region) return true;
        return ts.flags(if (wanted == .ref) wanted.ref.ty else head[1].term()).has_region;
    }

    if (way.by == .shared and wanted == .ref and ts.tag(wanted.ref.region) == .re_param) {
        // A borrow made here lasts only for this call. The impl must take
        // any such lifetime, even when its other lifetimes are tied together.
        var check: Outer = .{ .ts = ts, .region = wanted.ref.region };
        _ = try check.visit(head[0].term());
        _ = try check.visit(wanted.ref.ty);
        for (predicates) |p| _ = try check.visit(p);
        if (check.used) return true;
        way.linked = true;
        return false;
    }
    // A nested context can repeat a lifetime across several arguments.
    // Check both its Copy impl and the teardown at the actual drop.
    if (way.by == null and actual_context == .adt and wanted == .adt) {
        for (ts.items(wanted.adt.args)) |arg| if (arg.sort == .ty) {
            way.linked = true;
            return false;
        };
    }
    // Both operands are live reads. Their lifetimes need no relation if the
    // impl accepts each independently, including the bounds on its parameters.
    if (ts.tag(context) != .adt or !header.any_lifetimes) return true;
    const args = try ts.list(&.{.of(.ty, context)});
    if (!try blanket(solver, q.lang(.copy) orelse return true, args)) return true;
    if (wanted == .adt) {
        if (!independent(ts, head[1].term())) return true;
    } else if (wanted != .param) return true;
    const owner = ts.get(head[0].term());
    if (owner != .adt) return true;
    const params = ts.items(owner.adt.args);
    const values = ts.items(ts.get(value).adt.args);
    if (params.len != values.len) return true;
    for (params, values) |param, actual| switch (actual.sort) {
        .region => if (ts.tag(param.term()) != .re_param) return true,
        .ty => if (try shapes.holds(actual.term()) and ts.tag(param.term()) != .param) return true,
        .const_ => if (ts.flags(param.term()).has_region) return true,
    };

    // A borrowed element of Vec<T, I> must be unconstrained, but an
    // unrelated non-borrowed index I can have its own bounds.
    var required: std.ArrayList(Def) = .empty;
    defer required.deinit(shapes.a);
    for (predicates) |p| {
        // A wrapper can forward C to a payload, or require C: ReleaseIn<'id>.
        // Prove those bounds with the actual lifetimes at each live drop.
        if (ts.flags(p).has_region or (ts.tag(p) == .is_trait and ts.get(p).is_trait.trait == header.def)) {
            if (wanted != .param or ts.tag(p) != .is_trait) return true;
            const pred = ts.get(p).is_trait;
            if (pred.polarity != .positive or pred.constness != .not or pred.regions != 0) return true;
            way.linked = true;
            continue;
        }
        const bound = unary(ts, p) orelse return true;
        if (@import("../types/outlives.zig").indifferent(q.langOf(bound.tr))) continue;
        if (wanted == .param and bound.index == wanted.param.index) {
            try required.append(shapes.a, bound.tr);
            continue;
        }
        for (params, values) |param, actual| {
            if (ts.tag(param.term()) != .param or ts.get(param.term()).param.index != bound.index) continue;
            if (try shapes.holds(actual.term())) return true;
            break;
        } else return true;
    }
    // A bound such as C: Release must hold for every lifetime of C,
    // including each supertrait. Visit the same supertrait only once.
    var i: usize = 0;
    while (i < required.items.len) : (i += 1) {
        const tr = required.items[i];
        if (!try blanket(solver, tr, args)) return true;
        for (try q.superPredicates(tr)) |p| {
            const bound = unary(ts, p) orelse return true;
            if (bound.index != 0) return true;
            if (@import("../types/outlives.zig").indifferent(q.langOf(bound.tr))) continue;
            if (std.mem.indexOfScalar(Def, required.items, bound.tr) == null) try required.append(shapes.a, bound.tr);
        }
    }
    return false;
}

const Outer = struct {
    ts: ty.Types,
    region: Ty,
    used: bool = false,

    pub fn visit(s: *Outer, t: Ty) ty.Error!Ty {
        if (t == s.region) s.used = true;
        if (s.used or !s.ts.flags(t).has_region) return t;
        return @import("../types/fold.zig").mapChildren(s.ts, t, s);
    }
};

fn independent(ts: ty.Types, t: Ty) bool {
    if (ts.tag(t) != .adt) return false;
    for (ts.items(ts.get(t).adt.args)) |arg| if (arg.sort != .region or ts.tag(arg.term()) != .re_param) return false;
    return true;
}

fn blanket(solver: anytype, tr: Def, args: ty.List) !bool {
    const chosen = try solver.selectImpl(tr, args) orelse return false;
    const impl = try solver.q.impl(chosen.def);
    return impl.trait.?.any_lifetimes and independent(solver.ts, impl.self) and (try solver.q.predicates(chosen.def)).len == 0;
}

fn unary(ts: ty.Types, p: ty.Pred) ?struct { index: u32, tr: Def } {
    if (ts.tag(p) != .is_trait) return null;
    const pred = ts.get(p).is_trait;
    if (pred.polarity != .positive or pred.constness != .not or pred.regions != 0) return null;
    const args = ts.items(pred.args);
    if (args.len != 1 or ts.tag(args[0].term()) != .param) return null;
    return .{ .index = ts.get(args[0].term()).param.index, .tr = pred.trait };
}

/// What one drop ends. A struct or tuple without a teardown of its own ends
/// field by field in declaration order, and each field finds its own context.
pub const Part = struct { place: g.Place, with: ?g.Teardown = null, cleanup: g.Block = undefined };

/// Empty when no part has a context, so a value still owed is refused.
pub fn parts(s: anytype, l: g.Local) ![]Part {
    const linear = &s.facts.linear;
    if (linear.teardown.count() == 0) return &.{};
    const t = s.locals.items[@backingInt(l)].ty;
    if (!linear.holds(t)) return &.{};
    var out: std.ArrayList(Part) = .empty;
    try split(s, l, .of(l), t, &out, 0);
    for (out.items) |p| if (p.with != null) return out.items;
    return &.{};
}

fn split(s: anytype, l: g.Local, place: g.Place, t: Ty, out: *std.ArrayList(Part), depth: u32) !void {
    if (depth >= 64) return error.GapAggregateDropDepth;
    if (s.facts.linear.holds(t)) {
        if (try find(s, l, t)) |binding| {
            var with = binding;
            if (s.facts.behavior.get(t) == .drop) {
                if (with == .call) with.call.glue = true else with = .glue;
            }
            return out.append(s.a, .{ .place = place, .with = with });
        }
        if (!s.facts.linear.unit(t)) if (s.facts.parts(s.ts, t)) |fields| {
            for (s.ts.items(fields), 0..) |f, i| {
                const ft = f.term();
                if (s.facts.behavior.get(ft) != .drop and !s.facts.linear.holds(ft)) continue;
                try split(s, l, try s.project(place, .{ .field = .{ .index = @intCast(i), .ty = ft } }), ft, out, depth + 1);
            }
            return;
        };
    }
    if (s.facts.behavior.get(t) == .drop) try out.append(s.a, .{ .place = place });
}

/// The one named binding that lives longer than `l` and provides a context.
/// No binding leaves the drop out, so a value still owed is refused as before.
fn find(s: anytype, l: g.Local, value: Ty) !?g.Teardown {
    var out: ?g.Teardown = null;
    const args = s.h.params.len + @intFromBool(s.env != null);
    for (1..args + 1) |i| {
        const c: g.Local = @fromBackingInt(@as(u32, @intCast(i)));
        // Parameters end in reverse order, but one without a destructor stays readable.
        if (c == l or (i > @backingInt(l) and s.drops(c))) continue;
        if (try candidate(s, value, c, &out)) return .ambiguous;
    }
    for (s.active.items) |c| {
        if (c == l) break;
        if (@backingInt(c) <= args) continue;
        if (try candidate(s, value, c, &out)) return .ambiguous;
    }
    return out;
}

fn candidate(s: anytype, value: Ty, c: g.Local, out: *?g.Teardown) !bool {
    const info = s.locals.items[@backingInt(c)];
    if (info.name == .empty) return false;
    const way = (s.facts.linear.teardown.get(.{ .value = value, .binding = info.ty }) orelse return false) orelse return true;
    if (way.by == .mutable and !way.deref and !info.mutable) return false;
    if (out.* != null) return true;
    const place: g.Place = .of(c);
    // A new teardown in an instance cannot rely on the generic body's loan proof.
    out.* = .branded;
    if (way.linked and s.facts.part == .instance) return false;
    const callee = way.callee orelse return false;
    out.* = .{ .call = .{
        .callee = callee,
        .context = if (way.deref) try s.project(place, .deref) else place,
        .by = way.by,
        .ty = way.context,
        .linked = way.linked,
    } };
    return false;
}

/// Contextual drops that no owed value reaches are gone after initialization.
pub fn settle(a: A, b: *const g.Body, reached: []const bool) !g.Body {
    var out = b.*;
    if (reached.len == 0) return out;
    const blocks = try a.dupe(g.BlockInfo, b.blocks);
    for (blocks, reached) |*block, live| {
        if (block.terminator != .drop or block.terminator.drop.with == null or live) continue;
        // A consumer can end the obligation but leave ordinary fields to drop.
        if (block.terminator.drop.with.?.ordinary()) {
            block.terminator.drop.with = null;
            continue;
        }
        const target = block.terminator.drop.target;
        block.terminator = .{ .goto = target };
    }
    out.blocks = blocks;
    return out;
}

pub fn unwindOf(t: g.Terminator) ?g.Block {
    return switch (t) {
        inline .drop, .call, .assert, .false_unwind => |v| if (v.unwind == .cleanup) v.unwind.cleanup else null,
        .goto, .switch_int, .tail_call, .yield, .false_edge, .return_, .unwind_resume, .unwind_terminate, .unreachable_, .canceled => null,
    };
}

/// Calls that unwind to one cleanup can disagree about what their body still owes and which contexts
/// it still has. Joined, a context that moved after the value ended would look needed. So each state
/// gets a cleanup of its own, and calls that agree about the ends below a block share it.
pub const Ends = struct {
    a: A,
    of: *const g.Body,
    blocks: std.ArrayList(g.BlockInfo),
    /// The contextual ends in cleanup.
    drops: []const g.Block,
    /// What the drops meet on the way of the unwind at hand.
    key: []State,
    /// The drops below each block, a row of bits each. Only cleanup has any.
    below: std.DynamicBitSetUnmanaged,
    copies: std.StringHashMapUnmanaged(g.Block) = .empty,
    /// Blocks that stand for one state already.
    used: std.DynamicBitSetUnmanaged,

    const State = enum(u8) { free, owed, lost };

    /// Null for a body without such an end.
    pub fn init(a: A, b: *const g.Body) !?Ends {
        var drops: std.ArrayList(g.Block) = .empty;
        for (b.blocks, 0..) |block, i| if (block.cleanup and block.terminator == .drop and block.terminator.drop.with != null) {
            try drops.append(a, @fromBackingInt(@as(u32, @intCast(i))));
        };
        const n = drops.items.len;
        if (n == 0) return null;
        var out: Ends = .{
            .a = a,
            .of = b,
            .blocks = .empty,
            .drops = drops.items,
            .key = try a.alloc(State, n),
            .below = try .initEmpty(a, try std.math.mul(usize, b.blocks.len, n)),
            .used = try .initEmpty(a, b.blocks.len),
        };
        try out.blocks.appendSlice(a, b.blocks);
        const above = try a.alloc(std.ArrayList(g.Block), b.blocks.len);
        @memset(above, .empty);
        for (b.blocks, 0..) |block, i| if (block.cleanup) if (try next(block.terminator)) |to| try above[@backingInt(to)].append(a, @fromBackingInt(@as(u32, @intCast(i))));
        var work: std.ArrayList(g.Block) = .empty;
        for (drops.items, 0..) |d, bit| {
            try work.append(a, d);
            while (work.pop()) |x| {
                const at = @as(usize, @backingInt(x)) * n + bit;
                if (out.below.isSet(at)) continue;
                out.below.set(at);
                try work.appendSlice(a, above[@backingInt(x)].items);
            }
        }
        return out;
    }

    /// Where a cleanup block goes: it is a chain of drops.
    fn next(t: g.Terminator) !?g.Block {
        return switch (t) {
            .goto => |to| to,
            .drop => |v| v.target,
            .unwind_resume, .unwind_terminate, .unreachable_ => null,
            else => error.InvalidCleanup,
        };
    }

    /// `from` unwinds to `head` with the state in `key`.
    pub fn enter(s: *Ends, from: g.Block, head: g.Block) !void {
        const n = s.drops.len;
        var link: ?g.Block = null;
        var at = head;
        while (true) {
            const name = try s.a.alloc(u8, 4 + n);
            std.mem.writeInt(u32, name[0..4], @backingInt(at), .little);
            var any = false;
            for (s.key, name[4..], 0..) |state, *to, bit| {
                const here = s.below.isSet(@as(usize, @backingInt(at)) * n + bit);
                any = any or here;
                to.* = @backingInt(if (here) state else .free);
            }
            // Nothing below looks at a context.
            if (!any) return s.point(link orelse from, link == null, at);
            const slot = try s.copies.getOrPut(s.a, name);
            if (!slot.found_existing) {
                slot.value_ptr.* = if (s.used.isSet(@backingInt(at))) copy: {
                    const id = std.math.cast(u32, s.blocks.items.len) orelse return error.TooManyBlocks;
                    try s.blocks.append(s.a, s.of.blocks[@backingInt(at)]);
                    break :copy @fromBackingInt(id);
                } else at;
                s.used.set(@backingInt(at));
            }
            const mine = slot.value_ptr.*;
            s.point(link orelse from, link == null, mine);
            if (slot.found_existing) return;
            link = mine;
            at = (try next(s.of.blocks[@backingInt(at)].terminator)) orelse return;
        }
    }
    fn point(s: *Ends, x: g.Block, unwinds: bool, to: g.Block) void {
        switch (s.blocks.items[@backingInt(x)].terminator) {
            inline .drop, .call, .assert, .false_unwind => |*v, tag| if (unwinds) {
                v.unwind = .{ .cleanup = to };
            } else if (tag == .drop) {
                v.target = to;
            } else unreachable,
            .goto => |*v| v.* = to,
            else => unreachable,
        }
    }

    pub fn body(s: *Ends) !g.Body {
        var out = s.of.*;
        out.blocks = s.blocks.items;
        return out;
    }
};

test "rust.flow calls that agree about contextual ends share a cleanup" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const origin: @FieldType(g.BlockInfo, "origin") = .{ .place = .{ .buffer = @fromBackingInt(0), .node = .none }, .token = @fromBackingInt(0) };
    const at = struct {
        fn at(i: u32) g.Block {
            return @fromBackingInt(i);
        }
    }.at;
    const place: g.Place = .of(@fromBackingInt(1));
    var blocks: [7]g.BlockInfo = @splat(.{ .origin = origin, .statements = .{}, .terminator = .return_ });
    for (blocks[0..3], 1..) |*b, i| b.terminator = .{ .false_unwind = .{ .real = at(@intCast(i)), .unwind = .{ .cleanup = at(4) } } };
    for (blocks[4..]) |*b| b.cleanup = true;
    blocks[4].terminator = .{ .drop = .{ .place = place, .target = at(5), .unwind = .terminate, .with = .ambiguous } };
    blocks[5].terminator = .{ .drop = .{ .place = place, .target = at(6), .unwind = .terminate } };
    blocks[6].terminator = .unwind_resume;
    const body: g.Body = .{ .phase = .built, .owner = .none, .args = 1, .locals = &.{}, .blocks = &blocks, .statements = &.{}, .statement_origins = &.{}, .targets = &.{}, .operands = &.{}, .projections = &.{}, .promoted = &.{}, .asms = &.{}, .annotations = &.{} };
    var ends = (try Ends.init(arena.allocator(), &body)).?;
    for ([_]Ends.State{ .owed, .free, .owed }, 0..) |state, i| {
        ends.key[0] = state;
        try ends.enter(at(@intCast(i)), at(4));
    }
    const out = (try ends.body()).blocks;
    // One end more, and what comes after it stays shared.
    try t.expectEqual(8, out.len);
    for ([_]u32{ 4, 7, 4 }, out[0..3]) |want, b| try t.expectEqual(at(want), unwindOf(b.terminator).?);
    try t.expectEqual(at(5), out[7].terminator.drop.target);
    blocks[4].terminator.drop.with = null;
    try t.expectEqual(null, try Ends.init(arena.allocator(), &body));
}
