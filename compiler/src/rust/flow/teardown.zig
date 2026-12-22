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
const Way = struct { callee: Ty, context: Ty, by: ?g.BorrowKind, deref: bool };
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
        var impls = q.implsOf(tr, query.SelfKey.of(ts, value));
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
                ways[n] = .{ .callee = undefined, .context = binding, .by = null, .deref = false };
                n += 1;
            }
            if (target != .ref or target.ref.mutability == .mut) for ([_]ty.Mutability{ .not, .mut }) |m| {
                const context = try ts.make(.{ .ref = .{ .region = .re_erased, .mutability = m, .ty = place } });
                ways[n] = .{ .callee = undefined, .context = context, .by = if (m == .mut) .mutable else .shared, .deref = target == .ref };
                n += 1;
            };
            var found: ?Way = null;
            var several = false;
            for (ways[0..n]) |*way| {
                const args = try ts.list(&.{ .of(.ty, value), .of(.ty, way.context) });
                const chosen = try solver.selectImpl(tr, args) orelse continue;
                const header = (try q.impl(chosen.def)).trait.?;
                // An erased context matches `&'static C`, which no binding is known to hold.
                const wanted = ts.get(ts.items(header.args)[1].term());
                if (wanted == .ref and ts.tag(wanted.ref.region) == .re_static) continue;
                // The body's types carry no regions, so nothing here could
                // compare a loan of the value with one of its context.
                const inner = if (ts.tag(way.context) == .ref) ts.get(way.context).ref.ty else way.context;
                if (try shapes.holds(value) or try shapes.holds(inner)) return error.GapTeardownBrand;
                for (try q.predicates(chosen.def)) |p| if (ts.tag(p) == .outlives_region) return error.GapTeardownBrand;
                for (ts.items(header.args), 0..) |arg, i| {
                    var t = arg.term();
                    if (i == 1 and ts.tag(t) == .ref) t = ts.get(t).ref.ty;
                    if (ts.flags(t).has_region) return error.GapTeardownBrand;
                }
                if (behavior.get(value) != .move) return error.GapTeardownGlue;
                if (method == null) {
                    const items = (try q.trait(tr)).items;
                    if (items.len != 1 or q.kind(items[0]) != .assoc_fn) return error.GapTeardownTrait;
                    const tys = ts.items(ts.get((try q.signature(items[0])).sig).sig.tys);
                    if (tys.len != 3 or tys[2].term() != Ty.unit) return error.GapTeardownTrait;
                    method = items[0];
                }
                way.callee = try ts.make(.{ .fn_def = .{ .def = method.?, .args = args } });
                if (found != null) several = true;
                found = way.*;
            }
            if (found == null) _ = out.remove(.{ .value = value, .binding = binding }) else slot.value_ptr.* = if (several) null else found;
        }
    }
    return out;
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
        if (try find(s, l, t)) |with| return out.append(s.a, .{ .place = place, .with = with });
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
    out.* = .{ .call = .{ .callee = way.callee, .context = if (way.deref) try s.project(place, .deref) else place, .by = way.by, .ty = way.context } };
    return false;
}

/// Contextual drops that no owed value reaches are gone after initialization.
pub fn settle(a: A, b: *const g.Body, reached: []const bool) !g.Body {
    var out = b.*;
    if (reached.len == 0) return out;
    const blocks = try a.dupe(g.BlockInfo, b.blocks);
    for (blocks, reached) |*block, live| {
        if (block.terminator != .drop or block.terminator.drop.with == null or live) continue;
        const target = block.terminator.drop.target;
        block.terminator = .{ .goto = target };
    }
    out.blocks = blocks;
    return out;
}
