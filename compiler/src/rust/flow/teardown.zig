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
const Choice = union(enum) { ambiguous, brand, glue, call: Way };
pub const Ways = IdMap(Key, Choice);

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
            var brand = false;
            var glue = false;
            for (ways[0..n]) |*way| {
                const args = try ts.list(&.{ .of(.ty, value), .of(.ty, way.context) });
                const chosen = try solver.selectImpl(tr, args) orelse continue;
                const header = (try q.impl(chosen.def)).trait.?;
                // An erased context matches `&'static C`, which no binding is known to hold.
                const wanted = ts.get(ts.items(header.args)[1].term());
                if (wanted == .ref and ts.tag(wanted.ref.region) == .re_static) continue;
                if (behavior.get(value) != .move) {
                    glue = true;
                    break;
                }
                // A by-value Context<'a> accepted for every 'a needs no comparison
                // with a loan of the value. The binding is read at the drop.
                const context_args = if (wanted == .adt) ts.items(wanted.adt.args) else &.{};
                const independent = way.by == null and context_args.len == 1 and context_args[0].sort == .region and
                    ts.tag(context_args[0].term()) == .re_param;
                const inner = if (ts.tag(way.context) == .ref) ts.get(way.context).ref.ty else way.context;
                if (try shapes.holds(value) or (!independent and try shapes.holds(inner))) brand = true;
                for (try q.predicates(chosen.def)) |p| if (ts.tag(p) == .outlives_region or (independent and ts.flags(p).has_region)) {
                    brand = true;
                    break;
                };
                for (ts.items(header.args), 0..) |arg, i| {
                    if (i == 1 and independent) continue;
                    var t = arg.term();
                    if (i == 1 and ts.tag(t) == .ref) t = ts.get(t).ref.ty;
                    if (ts.flags(t).has_region) brand = true;
                }
                if (brand) break;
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
            if (glue) {
                slot.value_ptr.* = .glue;
            } else if (brand) {
                slot.value_ptr.* = .brand;
            } else if (found) |way| {
                slot.value_ptr.* = if (several) .ambiguous else .{ .call = way };
            } else _ = out.remove(.{ .value = value, .binding = binding });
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
    const way = switch (s.facts.linear.teardown.get(.{ .value = value, .binding = info.ty }) orelse return false) {
        .ambiguous => return true,
        .glue => {
            out.* = .glue;
            return false;
        },
        .brand => {
            out.* = .brand;
            return false;
        },
        .call => |way| way,
    };
    if (way.by == .mutable and !way.deref and !info.mutable) return false;
    if (out.*) |previous| return previous != .brand;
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
        if (block.terminator.drop.with.? == .glue) {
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
    blocks[4].terminator.drop.with = .glue;
    const ordinary = try settle(arena.allocator(), &body, &@as([7]bool, @splat(false)));
    try t.expect(ordinary.blocks[4].terminator == .drop and ordinary.blocks[4].terminator.drop.with == null);
    blocks[4].terminator.drop.with = null;
    try t.expectEqual(null, try Ends.init(arena.allocator(), &body));
}
