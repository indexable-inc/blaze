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

/// How one binding type provides the context of one value type.
const Way = struct { callee: Ty, context: Ty, by: ?g.BorrowKind, deref: bool };
const Key = struct { value: Ty, binding: Ty };
/// Null when the same binding provides two contexts.
pub const Ways = IdMap(Key, ?Way);

/// Each type with an impl meets each distinct binding type of the body once.
pub fn collect(solver: anytype, build: anytype, held: anytype, bindings: []const Ty, ends: *IdMap(Ty, void)) !Ways {
    const behavior = &build.behavior;
    const q = solver.q;
    const ts = solver.ts;
    const a = solver.table.a;
    var out: Ways = .empty;
    const legacy = q.lang(.drop_with);
    if (legacy == null and build.contexts.count() == 0) return out;
    var method: ?Def = null;
    var it = behavior.iterator();
    while (it.next()) |entry| {
        const value = entry.key_ptr.*;
        if (ts.tag(value) != .adt) continue;
        const id = held.find(value) orelse continue;
        if (!held.nodes.items[id].bits().linear) continue;
        const ending = build.endings.get(value);
        if (ending == null) {
            var impls = q.implsOf(solver.table.home, legacy orelse continue, query.SelfKey.of(ts, value));
            if (impls.next() == null) continue;
        } else if (!build.contexts.contains(value)) continue;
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
                if (ending) |item| {
                    if (way.context != item.context.?) continue;
                    way.callee = item.finish;
                    if (found != null) several = true;
                    found = way.*;
                    continue;
                }
                const tr = legacy.?;
                const args = try ts.list(&.{ .of(.ty, value), .of(.ty, way.context) });
                const chosen = try solver.selectImpl(tr, args) orelse continue;
                const header = (try q.impl(chosen.def)).trait.?;
                // An erased context matches `&'static C`, which no binding is known to hold.
                const wanted = ts.get(ts.items(header.args)[1].term());
                if (wanted == .ref and ts.tag(wanted.ref.region) == .re_static) continue;
                if (entry.value_ptr.* == .copy) return error.GapTeardownCopy;
                if (method == null) {
                    const items = (try q.trait(tr)).items;
                    if (items.len != 1 or q.kind(items[0]) != .assoc_fn) return error.GapTeardownTrait;
                    const tys = ts.items(ts.get((try q.signature(items[0])).sig).sig.tys);
                    if (tys.len != 3 or tys[2].term() != Ty.unit) return error.GapTeardownTrait;
                    for (tys[0..2], 0..) |arg, i| {
                        const param = ts.get(arg.term());
                        if (param != .param or param.param.index != i) return error.GapTeardownTrait;
                    }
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

/// The one named binding that lives longer than `l` and provides a context. One that is hidden by a later
/// binding of its name is no choice, just as for a `using` parameter. Two names for one value are one choice.
/// No binding leaves the drop out, so a value still owed is refused as before.
fn find(s: anytype, l: g.Local, value: Ty) !?g.Teardown {
    var fit: std.ArrayList(Context) = .empty;
    const args = s.h.params.len + @intFromBool(s.env != null);
    for (1..args + 1) |i| {
        const c: g.Local = @fromBackingInt(@as(u32, @intCast(i)));
        // Parameters end in reverse order, but one without a destructor stays readable.
        if (c == l or (i > @backingInt(l) and s.drops(c))) continue;
        if (candidate(s, value, c)) |x| try fit.append(s.a, x);
    }
    for (s.active.items) |c| {
        if (c == l) break;
        if (@backingInt(c) <= args) continue;
        if (candidate(s, value, c)) |x| try fit.append(s.a, x);
    }
    var only: ?Context = null;
    for (fit.items, 1..) |x, after| {
        for (fit.items[after..]) |later| {
            if (s.locals.items[@backingInt(later.local)].name == s.locals.items[@backingInt(x.local)].name) break;
            if (original(s, later.local) == original(s, x.local)) break;
        } else {
            if (only != null) return .ambiguous;
            only = x;
        }
    }
    const x = only orelse return null;
    const way = x.way orelse return .ambiguous;
    const place: g.Place = .of(x.local);
    return .{ .call = .{ .callee = way.callee, .context = if (way.deref) try s.project(place, .deref) else place, .by = way.by, .ty = way.context } };
}

/// `way` is null where several impls fit.
const Context = struct { local: g.Local, way: ?Way };
fn candidate(s: anytype, value: Ty, c: g.Local) ?Context {
    const info = s.locals.items[@backingInt(c)];
    if (info.name == .empty) return null;
    const found = s.facts.linear.teardown.get(.{ .value = value, .binding = info.ty }) orelse return null;
    if (found) |way| if (way.by == .mutable and !way.deref and !info.mutable) return null;
    return .{ .local = c, .way = found };
}

/// The first binding of the value in `l`, where no binding on the way can change.
fn original(s: anytype, l: g.Local) g.Local {
    var at = l;
    while (s.renamed.get(at)) |from| at = from;
    return at;
}

/// Contextual drops that no owed value reaches are gone after initialization.
pub fn settle(a: A, b: *const g.Body, plan: @import("linear.zig").Plan) !g.Body {
    const reached = plan.reached;
    var out = b.*;
    if (reached.len == 0) return out;
    const blocks = try a.dupe(g.BlockInfo, b.blocks);
    for (blocks, reached, plan.glue) |*block, live, glue| {
        if (block.terminator != .drop or block.terminator.drop.with == null) continue;
        if (live) {
            // A consumer can join an already discharged input with a fresh value.
            // One initialization flag cannot distinguish those two live values.
            if (glue and plan.consumes) return error.GapTeardownPart;
            continue;
        }
        // In particular, end owns its receiver. Drop elaboration still has to
        // account for its remaining fields on both return and unwind.
        if (glue) {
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
            .switch_int, .call, .tail_call, .assert, .yield, .false_edge, .false_unwind, .return_, .canceled => error.InvalidCleanup,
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
            .switch_int, .tail_call, .yield, .false_edge, .return_, .unwind_resume, .unwind_terminate, .unreachable_, .canceled => unreachable,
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
