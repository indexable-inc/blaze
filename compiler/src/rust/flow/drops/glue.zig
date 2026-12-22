//! A destructor gets the intact value. Its fields follow it in declaration
//! order, including when a destructor panics. A second panic terminates.
const std = @import("std");
const IdMap = @import("../../map.zig").Map;
const g = @import("../graph.zig");
const ty = @import("../../types/ty.zig");
const types = @import("../../types/mod.zig");
const Origin = @import("../../body/hir.zig").Origin;
const Def = @import("../../ids.zig").Def;
const A = std.mem.Allocator;

pub fn expand(a: A, ts: ty.Types, q: anytype, cache: *types.solve.Cache, b: *const g.Body) !g.Body {
    if (b.phase != .lowered) return error.ExpectedLoweredDropGlue;
    const drops = for (b.blocks) |block| {
        if (block.terminator == .drop) break true;
    } else false;
    const derefs = for (b.projections) |step| {
        if (step == .deref) break true;
    } else false;
    if (!drops and !derefs) return b.*;
    var table = types.infer.Table.init(a, ts);
    table.erased = true;
    var solver = types.solve.Solver(@TypeOf(q)).init(q, &table, cache, .no_args);
    const out = if (drops) try apply(a, ts, &solver, b) else b.*;
    return @import("boxes.zig").lower(a, ts, &solver, &out);
}

pub fn needsDrop(solver: anytype, t: ty.Ty) !bool {
    var s = Glue{ .a = solver.table.a, .ts = solver.ts };
    const p = try s.plan(solver, t, 0);
    return if (p.open) error.GapOpaqueDropGlue else !p.empty();
}

const Field = struct { variant: u32 = 0, projection: g.Projection, t: ty.Ty };
const Callee = struct { item: ty.Ty, receiver: ty.Ty };
const Plan = struct {
    method: ?Callee = null,
    /// What a box owns ends first, out of line: its type can contain the box.
    contents: ?Callee = null,
    fields: g.Range = .{},
    tag: ?ty.Ty = null,
    array: ?struct { elem: ty.Ty, len: ?ty.Const } = null,
    calls: u32 = 0,
    height: usize = 0,
    /// An opaque type below hides what it owes. The instance that names it drops it.
    open: bool = false,
    fn empty(p: Plan) bool {
        return p.method == null and p.contents == null and p.fields.len == 0 and p.array == null and !p.open;
    }
};

const Glue = struct {
    a: A,
    ts: ty.Types,
    plans: IdMap(ty.Ty, ?Plan) = .empty,
    fields: std.ArrayList(Field) = .empty,
    targets: std.ArrayList(g.Target) = .empty,
    locals: std.ArrayList(g.LocalInfo) = .empty,
    blocks: std.ArrayList(g.BlockInfo) = .empty,
    projections: std.ArrayList(g.Projection) = .empty,
    operands: std.ArrayList(g.Operand) = .empty,
    statements: std.ArrayList(g.Statement) = .empty,
    origins: std.ArrayList(Origin) = .empty,
    unit: ?g.Local = null,

    fn destructor(s: *Glue, solver: anytype, t: ty.Ty) !?ty.Ty {
        const tr = solver.q.lang(.drop) orelse return error.GapDropLangItem;
        const args = try s.ts.list(&.{.of(.ty, t)});
        if (try solver.selectImpl(tr, args) == null) return null;
        var method: ?Def = null;
        for ((try solver.q.trait(tr)).items) |item| {
            if (solver.q.kind(item) != .assoc_fn) continue;
            // The trait can also expose a pinned receiver. Glue supplies
            // a plain mutable reference to the intact value.
            const sig = try solver.q.signature(item);
            if (!sig.has_self or sig.is_async) continue;
            const terms = s.ts.items(s.ts.get(sig.sig).sig.tys);
            if (terms.len != 2 or terms[1].term() != ty.Ty.unit) continue;
            const receiver = s.ts.get(terms[0].term());
            if (receiver != .ref or receiver.ref.mutability != .mut) continue;
            const target = s.ts.get(receiver.ref.ty);
            if (target != .param or target.param.index != 0) continue;
            if (method != null) return error.GapAmbiguousDestructor;
            method = item;
        }
        const id = method orelse return error.GapMissingDestructor;
        const inst = try types.select.resolveInstance(solver, id, args);
        if (inst.def == id) {
            const node = solver.q.node(id);
            if (node != .item_fn or node.item_fn.body == .none) return error.GapMissingDestructorImpl;
        }
        return try s.ts.make(.{ .fn_def = .{ .def = inst.def, .args = inst.args } });
    }

    fn reserve(s: *Glue, n: usize) !g.Range {
        const start = s.fields.items.len;
        if (n > std.math.maxInt(u32) - start) return error.TooManyDropFields;
        try s.fields.resize(s.a, start + n);
        return .{ .start = @intCast(start) };
    }

    fn field(s: *Glue, solver: anytype, p: *Plan, index: usize, t: ty.Ty, depth: usize) !void {
        if ((try s.plan(solver, t, depth + 1)).empty()) return;
        s.fields.items[p.fields.start + p.fields.len] = .{ .projection = .{ .field = .{ .index = @intCast(index), .ty = t } }, .t = t };
        p.fields.len += 1;
    }

    fn plan(s: *Glue, solver: anytype, t: ty.Ty, depth: usize) anyerror!Plan {
        if (depth >= 96) return error.GapDropGlueDepth;
        const entry = try s.plans.getOrPut(s.a, t);
        if (entry.found_existing) return entry.value_ptr.* orelse return error.RecursiveDropType;
        entry.value_ptr.* = null;
        var p: Plan = .{};
        switch (s.ts.get(t)) {
            .prim, .arbitrary_int, .ref, .ptr, .fn_ptr, .fn_def, .foreign => {},
            // A pattern restricts the values of a type, not its ownership.
            // So does a witness.
            inline .pattern, .via => |v| {
                const nested = try s.plan(solver, v.ty, depth + 1);
                s.plans.getPtr(t).?.* = nested;
                return nested;
            },
            .alias => {
                if (comptime !@hasDecl(@TypeOf(solver.*), "normalize")) return error.GapDropAlias;
                var concrete = t;
                if ((try solver.normalize(&concrete)).status != .yes) return error.GapDropAlias;
                if (concrete == t) {
                    if (s.ts.get(t).alias.kind != .opaque_) return error.GapDropAlias;
                    p.open = true;
                    s.plans.getPtr(t).?.* = p;
                    return p;
                }
                const nested = try s.plan(solver, concrete, depth + 1);
                s.plans.getPtr(t).?.* = nested;
                return nested;
            },
            .tuple => |tuple| {
                const fields = s.ts.items(tuple.elems);
                p.fields = try s.reserve(fields.len);
                for (fields, 0..) |arg, i| try s.field(solver, &p, i, arg.term(), depth);
            },
            .closure => |closure| {
                const fields = s.ts.items(try types.fold.subst(s.ts, (try solver.closure(closure.def)).captures, closure.args));
                p.fields = try s.reserve(fields.len);
                for (fields, 0..) |arg, i| try s.field(solver, &p, i, arg.term(), depth);
            },
            .array => |array| {
                if (!(try s.plan(solver, array.elem, depth + 1)).empty()) blk: {
                    const n = s.ts.get(array.len);
                    if (n != .ct_int) return error.GapDropArrayLength;
                    const count = n.ct_int;
                    if (count.w0 | count.w1 | count.w2 | count.w3 == 0) break :blk;
                    if (count.w2 | count.w3 != 0) return error.GapDropArrayLength;
                    p.array = .{ .elem = array.elem, .len = array.len };
                    p.open = s.plans.get(array.elem).?.?.open;
                    p.height = s.plans.get(array.elem).?.?.height + 1;
                    if (p.height >= 96) return error.GapDropGlueDepth;
                }
            },
            .slice => |slice| if (!(try s.plan(solver, slice.elem, depth + 1)).empty()) {
                p.array = .{ .elem = slice.elem, .len = null };
                p.open = s.plans.get(slice.elem).?.?.open;
                p.height = s.plans.get(slice.elem).?.?.height + 1;
                if (p.height >= 96) return error.GapDropGlueDepth;
            },
            .adt => |adt| blk: {
                const info = try solver.q.adt(adt.def);
                if (info.flags.manually_drop) break :blk;
                if (info.flags.owned_box) {
                    const held = s.ts.items(adt.args)[0].term();
                    switch (s.ts.tag(held)) {
                        .prim, .arbitrary_int, .ref, .ptr, .fn_ptr, .fn_def => {},
                        else => p.contents = .{
                            .item = try s.ts.make(.{ .fn_def = .{ .def = solver.q.lang(.drop_glue) orelse return error.GapDropGlueLangItem, .args = try s.ts.list(&.{.of(.ty, held)}) } }),
                            .receiver = try s.ts.make(.{ .ref = .{ .ty = held, .mutability = .mut, .region = .re_erased } }),
                        },
                    }
                }
                if (try s.destructor(solver, t)) |callee| p.method = .{
                    .item = callee,
                    .receiver = try s.ts.make(.{ .ref = .{ .ty = t, .mutability = .mut, .region = .re_erased } }),
                };
                if (info.kind == .union_) break :blk;
                var count: usize = 0;
                for (info.variants) |variant| count = try std.math.add(usize, count, variant.fields.len);
                p.fields = try s.reserve(count);
                for (info.variants, 0..) |variant, v| {
                    for (variant.fields, 0..) |id, i| {
                        const ft = try types.fold.subst(s.ts, try solver.q.typeOf(id), adt.args);
                        const before = p.fields.len;
                        try s.field(solver, &p, i, ft, depth);
                        if (before != p.fields.len) s.fields.items[p.fields.start + before].variant = @intCast(v);
                    }
                }
                if (p.fields.len != 0) {
                    if (info.repr.pack != null) return error.GapUnalignedDropGlue;
                    if (info.kind == .enum_) {
                        p.tag = .prim(info.repr.int orelse .isize);
                    }
                }
            },
            else => return error.GapDropGlueType,
        }
        // A compact type DAG can describe an exponentially large unrolled
        // ladder. Bound expansion before reserving any call blocks.
        p.calls = if (p.array) |arr| s.plans.get(arr.elem).?.?.calls else @as(u32, @intFromBool(p.method != null)) + @intFromBool(p.contents != null);
        for (s.fields.items[p.fields.start..][0..p.fields.len]) |child| {
            const nested = s.plans.get(child.t).?.?;
            p.open = p.open or nested.open;
            p.height = @max(p.height, nested.height + 1);
            if (p.height >= 96) return error.GapDropGlueDepth;
            p.calls += nested.calls;
            if (p.calls > 16384) return error.GapDropGlueExpansion;
        }
        s.plans.getPtr(t).?.* = p;
        return p;
    }

    fn temp(s: *Glue, t: ty.Ty, o: Origin) !g.Local {
        const id = std.math.cast(u32, s.locals.items.len) orelse return error.TooManyGlueLocals;
        try s.locals.append(s.a, .{ .ty = t, .mutable = true, .origin = o });
        return @fromBackingInt(id);
    }

    fn block(s: *Glue, term: g.Terminator, r: g.Range, o: Origin, cleanup: bool) !g.Block {
        const id = std.math.cast(u32, s.blocks.items.len) orelse return error.TooManyGlueBlocks;
        try s.blocks.append(s.a, .{ .terminator = term, .statements = r, .origin = o, .cleanup = cleanup });
        return @fromBackingInt(id);
    }

    fn call(s: *Glue, p: g.Place, callee: Callee, target: g.Block, unwind: g.Unwind, o: Origin, cleanup: bool) !g.Block {
        if (s.unit == null) s.unit = try s.temp(.unit, o);
        const receiver = g.Place.of(try s.temp(callee.receiver, o));
        const r: g.Range = .{ .start = @intCast(s.statements.items.len), .len = 1 };
        try s.statements.append(s.a, .{ .assign = .{ .place = receiver, .value = .{ .ref = .{ .kind = .mutable, .region = .erased, .place = p } } } });
        try s.origins.append(s.a, o);
        const args: g.Range = .{ .start = @intCast(s.operands.items.len), .len = 1 };
        try s.operands.append(s.a, .{ .move = receiver });
        return s.block(.{ .call = .{
            .callee = .{ .constant = .{ .ty = callee.item, .value = .zero_sized } },
            .args = args,
            .dest = .of(s.unit.?),
            .target = target,
            .unwind = unwind,
        } }, r, o, cleanup);
    }

    const Tail = struct { target: g.Block, unwind: g.Unwind };

    fn prepend(s: *Glue, p: g.Place, callee: Callee, next: Tail, source: g.BlockInfo, earlier: bool) !Tail {
        var out = next;
        out.target = try s.call(p, callee, next.target, next.unwind, source.origin, source.cleanup);
        if (earlier and !source.cleanup) if (try s.cleanupTail(next.unwind, source.origin)) |target| {
            out.unwind = .{ .cleanup = try s.call(p, callee, target, .terminate, source.origin, true) };
        };
        return out;
    }

    fn place(s: *Glue, l: g.Local, path: []const g.Projection) !g.Place {
        if (path.len > std.math.maxInt(u32) - s.projections.items.len) return error.TooManyDropProjections;
        const start = s.projections.items.len;
        try s.projections.appendSlice(s.a, path);
        return .{ .local = l, .path = .{ .start = @intCast(start), .len = @intCast(path.len) } };
    }

    fn dispatch(s: *Glue, p: g.Place, t: ty.Ty, targets: g.Range, otherwise: g.Block, o: Origin, cleanup: bool) !g.Block {
        const d = g.Place.of(try s.temp(t, o));
        const at = s.statements.items.len;
        try s.statements.append(s.a, .{ .assign = .{ .place = d, .value = .{ .discriminant = p } } });
        try s.origins.append(s.a, o);
        return s.block(.{ .switch_int = .{ .value = .{ .copy = d }, .ty = t, .targets = targets, .otherwise = otherwise, .names = .variants } }, .{ .start = @intCast(at), .len = 1 }, o, cleanup);
    }

    fn cleanupTail(s: *Glue, u: g.Unwind, o: Origin) !?g.Block {
        return switch (u) {
            .cleanup => |b| b,
            .resume_ => try s.block(.unwind_resume, .{}, o, true),
            .terminate, .unreachable_ => null,
        };
    }

    fn literal(s: *Glue, n: u32) !g.Operand {
        const v = try s.ts.make(.{ .ct_int = .{ .ty = .usize, .w0 = n, .w1 = 0, .w2 = 0, .w3 = 0 } });
        return .{ .constant = .{ .ty = .usize, .value = .{ .term = v } } };
    }

    fn write(s: *Glue, dest: g.Place, value: g.Rvalue, o: Origin) !g.Range {
        const at = s.statements.items.len;
        try s.statements.append(s.a, .{ .assign = .{ .place = dest, .value = value } });
        try s.origins.append(s.a, o);
        return .{ .start = @intCast(at), .len = 1 };
    }

    const Loop = struct { head: g.Block, step: g.Block };
    fn loop(s: *Glue, cursor: g.Place, current: g.Place, len: g.Operand, done: g.Block, o: Origin, cleanup: bool) !Loop {
        // Advance before calling the element destructor. Its unwind edge
        // resumes at the next element even if the first call panics.
        const index: g.Operand = .{ .copy = cursor };
        var step_range = try s.write(current, .{ .use = index }, o);
        _ = try s.write(cursor, .{ .binary = .{ .op = .add, .lhs = index, .rhs = try s.literal(1) } }, o);
        step_range.len = 2;
        const step = try s.block(.unreachable_, step_range, o, cleanup);
        const more = g.Place.of(try s.temp(.bool, o));
        const cond = try s.write(more, .{ .binary = .{ .op = .lt, .lhs = index, .rhs = len } }, o);
        const at = s.targets.items.len;
        try s.targets.append(s.a, .{ .value = 1, .block = step });
        const head = try s.block(.{ .switch_int = .{ .value = .{ .copy = more }, .ty = .bool, .targets = .{ .start = @intCast(at), .len = 1 }, .otherwise = done } }, cond, o, cleanup);
        return .{ .head = head, .step = step };
    }

    fn arrayLoop(s: *Glue, elem: ty.Ty, count: ?ty.Const, l: g.Local, path: *std.ArrayList(g.Projection), tail: Tail, source: g.BlockInfo, earlier: bool) anyerror!Tail {
        const o = source.origin;
        const cursor = g.Place.of(try s.temp(.usize, o));
        const current = g.Place.of(try s.temp(.usize, o));
        const size = if (count == null) g.Place.of(try s.temp(.usize, o)) else null;
        const len: g.Operand = if (count) |n| .{ .constant = .{ .ty = .usize, .value = .{ .term = n } } } else .{ .copy = size.? };
        const main = try s.loop(cursor, current, len, tail.target, o, source.cleanup);
        const cleanup = if (source.cleanup) null else try s.cleanupTail(tail.unwind, o);
        const panic = if (cleanup) |dest| try s.loop(cursor, current, len, dest, o, true) else null;
        try path.append(s.a, .{ .index = current.local });
        const element = try s.ladder(elem, l, path, .{ .target = main.head, .unwind = if (panic) |u| .{ .cleanup = u.head } else tail.unwind }, source, false, panic != null);
        _ = path.pop();
        s.blocks.items[@backingInt(main.step)].terminator = .{ .goto = element.target };
        const from: u32 = @intCast(s.statements.items.len);
        _ = try s.write(cursor, .{ .use = try s.literal(0) }, o);
        if (size) |dest| {
            // The length of a slice is beside the pointer that reaches it.
            if (path.items.len == 0 or path.items[path.items.len - 1] != .deref) return error.GapUnsizedFieldDrop;
            _ = try s.write(dest, .{ .unary = .{ .op = .ptr_metadata, .value = .{ .copy = try s.place(l, path.items[0 .. path.items.len - 1]) } } }, o);
        }
        const init: g.Range = .{ .start = from, .len = @as(u32, @intCast(s.statements.items.len)) - from };
        var result = Tail{ .target = try s.block(.{ .goto = main.head }, init, o, source.cleanup), .unwind = tail.unwind };
        if (panic) |u| {
            s.blocks.items[@backingInt(u.step)].terminator = .{ .goto = element.unwind.cleanup };
            if (earlier) result.unwind = .{ .cleanup = try s.block(.{ .goto = u.head }, init, o, true) };
        }
        return result;
    }

    // Build both continuations together. A nested enum branches once per
    // exit, even when its own destructor can unwind into its fields.
    // `shell`: something else ended what this box owned.
    fn ladder(s: *Glue, t: ty.Ty, l: g.Local, path: *std.ArrayList(g.Projection), tail: Tail, source: g.BlockInfo, shell: bool, earlier: bool) anyerror!Tail {
        const plan_info = s.plans.get(t).?.?;
        if (plan_info.array) |arr| return s.arrayLoop(arr.elem, arr.len, l, path, tail, source, earlier);
        const o = source.origin;
        const fields = s.fields.items[plan_info.fields.start..][0..plan_info.fields.len];
        var next = tail;
        var end = fields.len;
        const contents = if (shell) null else plan_info.contents;
        const need_cleanup = !source.cleanup and (earlier or plan_info.method != null or contents != null);
        const fallback = if (plan_info.tag != null and need_cleanup) try s.cleanupTail(tail.unwind, o) else null;
        var normal: g.Range = .{ .start = @intCast(s.targets.items.len) };
        var panic: g.Range = .{};
        if (plan_info.tag != null) {
            var n: u32 = 0;
            for (fields, 0..) |field_info, i| {
                if (i == 0 or fields[i - 1].variant != field_info.variant) n += 1;
            }
            normal.len = n;
            panic = .{ .start = normal.start + n, .len = if (fallback != null) n else 0 };
            try s.targets.resize(s.a, panic.start + panic.len);
        }
        var slot = normal.len;
        while (end != 0) {
            const v = fields[end - 1].variant;
            if (plan_info.tag != null) try path.append(s.a, .{ .downcast = v });
            var branch = tail;
            if (fallback) |target| branch.unwind = .{ .cleanup = target };
            while (end != 0 and fields[end - 1].variant == v) {
                end -= 1;
                const child = fields[end];
                try path.append(s.a, child.projection);
                const prior = end != 0 and fields[end - 1].variant == v;
                branch = try s.ladder(child.t, l, path, branch, source, false, need_cleanup or prior);
                _ = path.pop();
            }
            if (plan_info.tag != null) {
                _ = path.pop();
                slot -= 1;
                s.targets.items[normal.start + slot] = .{ .value = v, .block = branch.target };
                if (fallback != null) s.targets.items[panic.start + slot] = .{ .value = v, .block = branch.unwind.cleanup };
            } else next = branch;
        }
        if (plan_info.tag != null or plan_info.method != null or contents != null) {
            const p = try s.place(l, path.items);
            if (plan_info.tag) |tag| {
                next.target = try s.dispatch(p, tag, normal, tail.target, o, source.cleanup);
                if (fallback) |target| next.unwind = .{ .cleanup = try s.dispatch(p, tag, panic, target, o, true) };
            }
            if (plan_info.method) |method| {
                next = try s.prepend(p, method, next, source, earlier or contents != null);
            }
            if (contents) |callee| {
                try path.append(s.a, .deref);
                next = try s.prepend(try s.place(l, path.items), callee, next, source, earlier);
                _ = path.pop();
            }
        }
        return next;
    }
};

fn apply(a: A, ts: ty.Types, solver: anytype, b: *const g.Body) !g.Body {
    var s = Glue{ .a = a, .ts = ts };
    try s.targets.appendSlice(a, b.targets);
    try s.locals.appendSlice(a, b.locals);
    try s.blocks.appendSlice(a, b.blocks);
    try s.projections.appendSlice(a, b.projections);
    try s.operands.appendSlice(a, b.operands);
    try s.statements.appendSlice(a, b.statements);
    try s.origins.appendSlice(a, b.statement_origins);
    var path: std.ArrayList(g.Projection) = .empty;
    for (b.blocks, 0..) |source, i| {
        if (source.terminator != .drop) continue;
        const p = source.terminator.drop.place;
        for (b.projection(p)) |step| if (step == .subslice) return error.GapDropProjection;
        const t = try g.placeType(ts, b.locals, b.projections, p);
        // Keep the flag-guarded operation until substitution selects the glue.
        if (ts.flags(t).has_param) continue;
        if ((try s.plan(solver, t, 0)).open) continue;
        path.clearRetainingCapacity();
        try path.appendSlice(a, b.projection(p));
        const drop = source.terminator.drop;
        const next = try s.ladder(t, p.local, &path, .{ .target = drop.target, .unwind = drop.unwind }, source, drop.shell, false);
        s.blocks.items[i].terminator = .{ .goto = next.target };
    }
    var out = b.*;
    out.targets = s.targets.items;
    out.locals = s.locals.items;
    out.blocks = s.blocks.items;
    out.statements = s.statements.items;
    out.statement_origins = s.origins.items;
    out.operands = s.operands.items;
    out.projections = s.projections.items;
    return out;
}

const Fixture = struct {
    const query = @import("../../types/query.zig");
    const root = Def.fromRaw(1);
    const leaf = Def.fromRaw(2);
    const tr = Def.fromRaw(3);
    const method = Def.fromRaw(4);
    const outer = Def.fromRaw(5);
    const inner = Def.fromRaw(6);
    const parent_impl = Def.fromRaw(7);
    const leaf_impl = Def.fromRaw(8);

    ts: ty.Types,
    table: struct { a: A },
    q: Q,

    pub fn closure(_: *Fixture, _: Def) !query.Callable {
        return error.InvalidFixture;
    }
    pub fn selectImpl(s: *Fixture, _: Def, args: ty.Ty) !?types.select.Instance {
        const id = s.ts.get(s.ts.items(args)[0].term()).adt.def;
        return .{ .def = if (id == root) parent_impl else leaf_impl, .args = .no_args };
    }

    const Q = struct {
        variants: bool = false,
        field_ty: ty.Ty,
        ts: ty.Types,
        pub fn node(_: Q, _: Def) @import("../../syntax/tree.zig").Node {
            return .{ .stmt_empty = .{} };
        }
        pub fn signature(q: Q, id: Def) !query.Signature {
            const self_ty = try q.ts.make(.{ .param = .{ .index = 0, .name = .empty } });
            const input = if (id == method) try q.ts.make(.{ .ref = .{ .ty = self_ty, .region = .re_erased, .mutability = .mut } }) else q.field_ty;
            const terms = try q.ts.list(&.{ .of(.ty, input), .of(.ty, .unit) });
            return .{ .sig = try q.ts.make(.{ .sig = .{ .tys = terms, .flags = .{}, .abi = .empty } }), .regions = 0, .has_self = true, .constness = .not };
        }

        pub fn lang(_: Q, comptime _: query.LangItem) ?Def {
            return tr;
        }
        pub fn kind(_: Q, id: Def) @import("../../names/defs.zig").Kind {
            return if (id == tr) .trait else .assoc_fn;
        }
        pub fn name(_: Q, _: Def) @import("../../ids.zig").Symbol {
            return .empty;
        }
        pub fn parent(_: Q, _: Def) ?Def {
            return tr;
        }
        pub fn trait(_: Q, _: Def) !*const query.Trait {
            return comptime &.{ .items = &.{ Def.fromRaw(15), method }, .flags = .{} };
        }
        pub fn impl(_: Q, id: Def) !*const query.Impl {
            if (id == parent_impl) return comptime &.{ .trait = null, .self = .unit, .items = &.{outer}, .has_defaults = false };
            return comptime &.{ .trait = null, .self = .unit, .items = &.{inner}, .has_defaults = false };
        }
        pub fn generics(_: Q, _: Def) !*const query.Generics {
            return comptime &.{ .parent = null, .own = &.{.{ .sort = .ty, .name = .empty, .def = .none }}, .start = 0, .has_self = true, .late_regions = 0 };
        }
        pub fn adt(q: Q, id: Def) !*const query.Adt {
            if (q.variants and id == root) return comptime &.{ .kind = .enum_, .variants = &.{
                .{ .def = Def.fromRaw(13), .constructor = null, .shape = .unit, .fields = &.{}, .discriminant = .previous_plus_one },
                .{ .def = Def.fromRaw(14), .constructor = null, .shape = .record, .fields = &.{Def.fromRaw(9)}, .discriminant = .previous_plus_one },
            }, .repr = .{} };
            if (id == root) return comptime &.{ .kind = .struct_, .variants = &.{.{
                .def = root,
                .constructor = null,
                .shape = .record,
                .fields = &.{ Def.fromRaw(9), Def.fromRaw(10), Def.fromRaw(11) },
                .discriminant = .previous_plus_one,
            }}, .repr = .{} };
            return comptime &.{ .kind = .struct_, .variants = &.{.{
                .def = leaf,
                .constructor = null,
                .shape = .unit,
                .fields = &.{},
                .discriminant = .previous_plus_one,
            }}, .repr = .{} };
        }
        pub fn typeOf(q: Q, id: Def) !ty.Ty {
            return if (id == Def.fromRaw(10)) .bool else q.field_ty;
        }
    };
};

test "rust.flow destructor resolves impl and drops fields on normal and cleanup paths" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const ts: ty.Types = .{ .global = try a.create(ty.Global) };
    try ts.global.init(a);
    const root = try ts.make(.{ .adt = .{ .def = Fixture.root, .args = .no_args } });
    const leaf = try ts.make(.{ .adt = .{ .def = Fixture.leaf, .args = .no_args } });
    const o: Origin = .{ .place = .{ .buffer = @fromBackingInt(0), .node = @fromBackingInt(0) }, .token = @fromBackingInt(0) };
    const end: g.Block = @fromBackingInt(1);
    const b: g.Body = .{
        .phase = .lowered,
        .owner = Def.fromRaw(12),
        .args = 1,
        .locals = &.{ .{ .ty = .unit, .mutable = true, .origin = o }, .{ .ty = root, .mutable = false, .origin = o } },
        .blocks = &.{
            .{ .origin = o, .statements = .{ .len = 1 }, .terminator = .{ .drop = .{ .place = .of(@fromBackingInt(1)), .target = end, .unwind = .resume_ } } },
            .{ .origin = o, .statements = .{}, .terminator = .return_ },
        },
        .statements = &.{.{ .assign = .{ .place = .of(.ret), .value = .{ .use = .{ .constant = .{ .ty = .unit, .value = .zero_sized } } } } }},
        .statement_origins = &.{o},
        .targets = &.{},
        .operands = &.{},
        .projections = &.{},
        .promoted = &.{},
        .asms = &.{},
        .annotations = &.{},
    };
    var solver = Fixture{ .ts = ts, .table = .{ .a = a }, .q = .{ .ts = ts, .field_ty = leaf } };
    const out = try apply(a, ts, &solver, &b);
    try @import("../validate.zig").validate(&out);
    for (out.blocks) |bb| try t.expect(bb.terminator != .drop);
    const first = out.blocks[@backingInt(out.blocks[0].terminator.goto)];
    const call = first.terminator.call;
    try t.expectEqual(Fixture.outer, ts.get(call.callee.constant.ty).fn_def.def);
    try t.expectEqual(0, out.statements[first.statements.start].assign.value.ref.place.path.len);
    for ([_]g.Block{ call.target.?, call.unwind.cleanup }, [_]bool{ false, true }) |start, cleanup| {
        var next = start;
        for ([_]u32{ 0, 2 }) |field| {
            const bb = out.blocks[@backingInt(next)];
            try t.expectEqual(cleanup, bb.cleanup);
            const invoke = bb.terminator.call;
            try t.expectEqual(Fixture.inner, ts.get(invoke.callee.constant.ty).fn_def.def);
            if (cleanup) try t.expect(invoke.unwind == .terminate);
            const borrow = out.statements[bb.statements.start].assign.value.ref;
            try t.expectEqual(field, out.projection(borrow.place)[0].field.index);
            next = invoke.target.?;
        }
        if (cleanup) try t.expect(out.blocks[@backingInt(next)].terminator == .unwind_resume) else try t.expectEqual(end, next);
    }
    const len = try ts.make(.{ .ct_int = .{ .ty = .usize, .w0 = 100000, .w1 = 0, .w2 = 0, .w3 = 0 } });
    solver.q.field_ty = try ts.make(.{ .array = .{ .elem = leaf, .len = len } });
    const repeated = try apply(a, ts, &solver, &b);
    try @import("../validate.zig").validate(&repeated);
    try t.expect(repeated.blocks.len < 32);
    const begin = repeated.blocks[@backingInt(repeated.blocks[0].terminator.goto)].terminator.call;
    const head = repeated.blocks[@backingInt(begin.target.?)].terminator.goto;
    const sw_loop = repeated.blocks[@backingInt(head)].terminator.switch_int;
    const step = repeated.blocks[@backingInt(repeated.targets[sw_loop.targets.start].block)];
    try t.expectEqual(2, step.statements.len);
    const element = repeated.blocks[@backingInt(step.terminator.goto)].terminator.call;
    try t.expectEqual(head, element.target.?);
    try t.expect(repeated.blocks[@backingInt(element.unwind.cleanup)].terminator == .switch_int);
    solver.q.field_ty = leaf;
    solver.q.variants = true;
    const tagged = try apply(a, ts, &solver, &b);
    try @import("../validate.zig").validate(&tagged);
    const outer = tagged.blocks[@backingInt(tagged.blocks[0].terminator.goto)].terminator.call;
    for ([_]g.Block{ outer.target.?, outer.unwind.cleanup }, [_]bool{ false, true }) |id, cleanup| {
        const dispatch = tagged.blocks[@backingInt(id)];
        const sw = dispatch.terminator.switch_int;
        try t.expectEqual(cleanup, dispatch.cleanup);
        try t.expectEqual(1, sw.targets.len);
        const entry = tagged.targets[sw.targets.start];
        try t.expectEqual(1, entry.value);
        const call_block = tagged.blocks[@backingInt(entry.block)];
        const borrow = tagged.statements[call_block.statements.start].assign.value.ref;
        try t.expectEqual(1, tagged.projection(borrow.place)[0].downcast);
        try t.expectEqual(sw.otherwise.?, call_block.terminator.call.target.?);
    }
    solver.q.field_ty = root;
    try t.expectError(error.RecursiveDropType, apply(a, ts, &solver, &b));
}

test "rust.flow ordinary and default destructor receivers" {
    const rust = @import("../../mod.zig");
    const Input = struct {
        fn read(_: A, _: []const u8) anyerror![]const u8 {
            return
            \\fn f(_x:R,_y:U) {}
            \\#[lang="sized"] trait S {}
            \\#[lang="copy"] trait C {}
            \\#[lang="drop"] trait D {fn alternate(self: &Self){} fn release(&mut self){}}
            \\struct R;
            \\struct U;
            \\impl D for R {fn release(&mut self){}}
            \\impl D for U {fn alternate(self: &Self){}}
            ;
        }
    };
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const symbols = try a.create(rust.names.Symbols);
    try symbols.init(a);
    const ts: ty.Types = .{ .global = try a.create(ty.Global), .local = try a.create(ty.Types.Local) };
    try ts.global.init(a);
    try ts.local.?.init(a);
    const names = try rust.names.build(a, .{ .symbols = symbols, .id = @fromBackingInt(0), .name = "sample", .file = "flow.rs", .read = Input.read, .edition = .rust2024 });
    var db = try rust.items.Database(rust.names.Crate).init(a, symbols, ts.global, &.{&names}, &.{names.rows.len}, 1);
    var q = db.worker(a, 0);
    try q.buildIndex();
    const h = try rust.body.lower(a, &names, names.children(names.table.root)[0], symbols);
    const t = try rust.body.check(a, ts, &q, &h, .rust2024);
    var cache: rust.flow.Cache = .{};
    const result = try rust.flow.runWithItems(a, ts, &q, &cache, &h, &t, .unit, .rust2024, true);
    try std.testing.expect(result == .body);
    var kinds: u8 = 0;
    for (result.body.blocks) |bb| {
        if (bb.terminator != .call) continue;
        const id = ts.get(bb.terminator.call.callee.constant.ty).fn_def.def;
        try std.testing.expectEqualStrings("release", q.text(q.name(id)));
        kinds |= if (q.kind(q.parent(id).?) == .trait) @as(u8, 1) else 2;
    }
    try std.testing.expectEqual(3, kinds);
}
