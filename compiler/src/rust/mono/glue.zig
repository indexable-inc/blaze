//! The function that ends a value of one type. A destructor gets the intact value. Its fields follow
//! it in declaration order, including when a destructor panics. A second panic terminates.
//! What a field owes is the field type's own function, so each type is described once.
const std = @import("std");
const g = @import("../flow/graph.zig");
const ty = @import("../types/ty.zig");
const numbers = @import("../types/numbers.zig");
const types = @import("../types/mod.zig");
const boxes = @import("../flow/drops/boxes.zig");
const Origin = @import("../body/hir.zig").Origin;
const Def = @import("../ids.zig").Def;
const A = std.mem.Allocator;

pub const End = @import("../code/dispatch.zig").End;
const ArrayList = std.ArrayList;

/// The item whose instance ends a `t`. One argument more than `drop_glue` has marks a shell, so no
/// written item has the same name.
pub fn item(ts: ty.Types, q: anytype, t: ty.Ty, end: End) !ty.Ty {
    const def = q.lang(.drop_glue) orelse return error.GapDropGlueLangItem;
    const args: []const ty.Arg = &.{ .of(.ty, t), .of(.ty, .unit) };
    return ts.make(.{ .fn_def = .{ .def = def, .args = try ts.list(args[0..if (end == .shell) 2 else 1]) } });
}

/// `b` starts by dropping what its first argument points to, and ends in block 1. The drop becomes
/// the calls that it stands for.
pub fn expand(a: A, ts: ty.Types, solver: anytype, b: *const g.Body, end: End) !g.Body {
    return expandAs(a, ts, solver, b, end, .closed);
}

/// `open`: the types can name parameters, and a part whose type is one owes what only the caller knows.
pub const Form = enum { closed, open };

pub fn expandAs(a: A, ts: ty.Types, solver: anytype, b: *const g.Body, end: End, form: Form) !g.Body {
    const drop = b.blocks[0].terminator.drop;
    const path = b.projection(drop.place);
    const t = try g.placeType(ts, b.locals, b.projections, drop.place);
    var s = Glue{ .a = a, .ts = ts, .origin = b.blocks[0].origin, .local = drop.place.local, .form = form };
    try s.targets.appendSlice(a, b.targets);
    try s.locals.appendSlice(a, b.locals);
    try s.blocks.appendSlice(a, b.blocks);
    try s.projections.appendSlice(a, b.projections);
    try s.path.appendSlice(a, path);
    const next = try s.ladder(try s.plan(solver, t, end), .{ .target = drop.target, .unwind = drop.unwind });
    s.blocks.items[0].terminator = .{ .goto = next.target };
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

/// Whether a `t` owes an end. One that a parameter decides owes it.
pub fn owes(solver: anytype, t: ty.Ty, form: Form) !bool {
    return types.select.needsDrop(solver, t) catch |err| {
        const unsaid = err == error.NonConcreteDropType or err == error.UnnormalizedDropType;
        return if (form == .open and unsaid and solver.ts.flags(t).has_param) true else err;
    };
}

const Callee = struct {
    item: ty.Ty,
    receiver: ty.Ty,
    /// A field of a packed value may lie where no reference may point. It stays a drop: see `intrinsics.Rewrite.drop`.
    loose: bool = false,
};
const Field = struct { variant: u32, projection: g.Projection, end: Callee };
const Plan = struct {
    method: ?Callee = null,
    /// What a box owns ends first. The path leads to the pointer in the box.
    contents: ?struct { path: []const g.Projection, end: Callee } = null,
    fields: []const Field = &.{},
    tag: ?ty.Ty = null,
    array: ?struct { len: ?ty.Const, end: Callee } = null,
};

pub fn dropMethod(ts: ty.Types, q: anytype, tr: Def) !Def {
    var method: ?Def = null;
    for ((try q.trait(tr)).items) |member| {
        if (q.kind(member) != .assoc_fn) continue;
        // The trait can also expose a pinned receiver. Glue supplies
        // a plain mutable reference to the intact value.
        const sig = try q.signature(member);
        if (!sig.has_self or sig.suspends()) continue;
        const terms = ts.items(ts.get(sig.sig).sig.tys);
        if (terms.len != 2 or terms[1].term() != ty.Ty.unit) continue;
        const receiver = ts.get(terms[0].term());
        if (receiver != .ref or receiver.ref.mutability != .mut) continue;
        const target = ts.get(receiver.ref.ty);
        if (target != .param or target.param.index != 0) continue;
        if (method != null) return error.GapAmbiguousDestructor;
        method = member;
    }
    return method orelse error.GapMissingDestructor;
}

const Glue = struct {
    a: A,
    ts: ty.Types,
    origin: Origin,
    local: g.Local,
    form: Form,
    /// To the value.
    path: ArrayList(g.Projection) = .empty,
    targets: ArrayList(g.Target) = .empty,
    locals: ArrayList(g.LocalInfo) = .empty,
    blocks: ArrayList(g.BlockInfo) = .empty,
    projections: ArrayList(g.Projection) = .empty,
    operands: ArrayList(g.Operand) = .empty,
    statements: ArrayList(g.Statement) = .empty,
    origins: ArrayList(Origin) = .empty,
    unit: ?g.Local = null,

    fn destructor(s: *Glue, solver: anytype, t: ty.Ty) !?ty.Ty {
        const tr = solver.q.lang(.drop) orelse return error.GapDropLangItem;
        const args = try s.ts.list(&.{.of(.ty, t)});
        if (try solver.selectImpl(tr, args) == null) return null;
        const id = try dropMethod(s.ts, solver.q, tr);
        if (comptime @hasDecl(@TypeOf(solver.*), "provider")) {
            if (s.form == .open) {
                const from = try solver.provider(id, args) orelse return error.GapMissingDestructorImpl;
                return try s.ts.make(.{ .fn_def = .{ .def = from.def, .args = from.args } });
            }
        }
        const inst = try types.select.resolveInstance(solver, id, args);
        if (inst.def == id) {
            const node = solver.q.node(id);
            if (node != .item_fn or node.item_fn.body == .none) return error.GapMissingDestructorImpl;
        }
        return try s.ts.make(.{ .fn_def = .{ .def = inst.def, .args = inst.args } });
    }

    fn callee(s: *Glue, function: ty.Ty, t: ty.Ty) !Callee {
        return .{
            .item = function,
            .receiver = try s.ts.make(.{ .ref = .{ .ty = t, .mutability = .mut, .region = .re_erased } }),
        };
    }

    /// What ends a part of type `t`, or null when it owes nothing.
    fn part(s: *Glue, solver: anytype, t: ty.Ty) !?Callee {
        if (!try owes(solver, t, s.form)) return null;
        return try s.callee(try item(s.ts, solver.q, t, .whole), t);
    }

    fn list(s: *Glue, solver: anytype, args: []const ty.Arg) ![]const Field {
        var out: ArrayList(Field) = .empty;
        for (args, 0..) |arg, i| {
            if (try s.part(solver, arg.term())) |end| {
                try out.append(s.a, .{
                    .variant = 0,
                    .projection = .{ .field = .{ .index = @intCast(i), .ty = arg.term() } },
                    .end = end,
                });
            }
        }
        return out.items;
    }

    fn plan(s: *Glue, solver: anytype, t: ty.Ty, end: End) anyerror!Plan {
        const ts = s.ts;
        if (end == .shell and ts.tag(t) != .adt) return error.InvalidBoxShell;
        switch (ts.get(t)) {
            .prim, .arbitrary_int, .ref, .ptr, .fn_ptr, .fn_def, .foreign => return .{},
            // A pattern restricts the values of a type, not its ownership.
            .pattern => |v| return s.plan(solver, v.ty, end),
            .tuple => |tuple| return .{ .fields = try s.list(solver, ts.items(tuple.elems)) },
            inline .closure, .coroutine_closure => |closure| return .{ .fields = try s.list(
                solver,
                ts.items(try types.fold.subst(ts, (try solver.closure(closure.def)).captures, closure.args)),
            ) },
            .array => |array| {
                const last = try s.part(solver, array.elem) orelse return .{};
                const n = ts.get(array.len);
                if (s.form == .open and n != .ct_int) return .{ .array = .{ .len = array.len, .end = last } };
                if (n != .ct_int or n.ct_int.w2 | n.ct_int.w3 != 0) return error.GapDropArrayLength;
                return if (n.ct_int.w0 | n.ct_int.w1 == 0) .{} else .{ .array = .{ .len = array.len, .end = last } };
            },
            .slice => |slice| return if (try s.part(solver, slice.elem)) |last|
                .{ .array = .{ .len = null, .end = last } }
            else
                .{},
            .adt => |adt| {
                var p: Plan = .{};
                const info = try solver.q.adt(adt.def);
                if (info.flags.manually_drop) return p;
                if (end == .shell and !info.flags.owned_box) return error.InvalidBoxShell;
                if (info.flags.owned_box and end == .whole) {
                    if (try s.part(solver, ts.items(adt.args)[0].term())) |last| {
                        if (comptime !@hasDecl(@TypeOf(solver.*), "normalize")) return error.InvalidFixture;
                        p.contents = .{ .path = try boxes.pointer(s.a, ts, solver, t), .end = last };
                    }
                }
                if (try s.destructor(solver, t)) |method| p.method = try s.callee(method, t);
                if (info.kind == .union_) return p;
                var fields: ArrayList(Field) = .empty;
                for (info.variants, 0..) |variant, v| {
                    for (variant.fields, 0..) |id, i| {
                        var ft = try types.fold.subst(ts, try solver.q.typeOf(id), adt.args);
                        // A step into the field reads this type, so it must be the one that the field has.
                        if (comptime @hasDecl(@TypeOf(solver.*), "normalize")) {
                            if (ts.flags(ft).has_alias) {
                                _ = try solver.normalize(&ft);
                            }
                        }
                        var last = try s.part(solver, ft) orelse continue;
                        last.loose = info.repr.pack != null;
                        try fields.append(s.a, .{
                            .variant = @intCast(v),
                            .projection = .{ .field = .{ .index = @intCast(i), .ty = ft } },
                            .end = last,
                        });
                    }
                }
                p.fields = fields.items;
                if (p.fields.len != 0) {
                    if (info.kind == .enum_) p.tag = .prim(info.repr.int orelse .isize);
                }
                return p;
            },
            else => return error.GapDropGlueType,
        }
    }

    fn temp(s: *Glue, t: ty.Ty) !g.Local {
        const id = std.math.cast(u32, s.locals.items.len) orelse return error.TooManyGlueLocals;
        try s.locals.append(s.a, .{ .ty = t, .mutable = true, .origin = s.origin });
        return @fromBackingInt(id);
    }

    fn block(s: *Glue, term: g.Terminator, r: g.Range, cleanup: bool) !g.Block {
        const id = std.math.cast(u32, s.blocks.items.len) orelse return error.TooManyGlueBlocks;
        try s.blocks.append(s.a, .{ .terminator = term, .statements = r, .origin = s.origin, .cleanup = cleanup });
        return @fromBackingInt(id);
    }

    fn call(s: *Glue, p: g.Place, end: Callee, target: g.Block, unwind: g.Unwind, cleanup: bool) !g.Block {
        if (end.loose) return s.block(.{ .drop = .{ .place = p, .target = target, .unwind = unwind } }, .{}, cleanup);
        if (s.unit == null) s.unit = try s.temp(.unit);
        const receiver = g.Place.of(try s.temp(end.receiver));
        const r = try s.write(receiver, .{ .ref = .{ .kind = .mutable, .region = .erased, .place = p } });
        const args: g.Range = .{ .start = @intCast(s.operands.items.len), .len = 1 };
        try s.operands.append(s.a, .{ .move = receiver });
        return s.block(.{ .call = .{
            .callee = .{ .constant = .{ .ty = end.item, .value = .zero_sized } },
            .args = args,
            .dest = .of(s.unit.?),
            .target = target,
            .unwind = unwind,
        } }, r, cleanup);
    }

    const Tail = struct { target: g.Block, unwind: g.Unwind };

    /// Both continuations are built together. `earlier`: something before this can unwind into it.
    fn prepend(s: *Glue, steps: []const g.Projection, end: Callee, next: Tail, earlier: bool) !Tail {
        const len = s.path.items.len;
        try s.path.appendSlice(s.a, steps);
        defer s.path.shrinkRetainingCapacity(len);
        const p = try s.place();
        var out = next;
        out.target = try s.call(p, end, next.target, next.unwind, false);
        if (earlier) {
            if (try s.cleanupTail(next.unwind)) |target| {
                out.unwind = .{ .cleanup = try s.call(p, end, target, .terminate, true) };
            }
        }
        return out;
    }

    fn place(s: *Glue) !g.Place {
        const start = s.projections.items.len;
        if (s.path.items.len > std.math.maxInt(u32) - start) return error.TooManyDropProjections;
        try s.projections.appendSlice(s.a, s.path.items);
        return .{ .local = s.local, .path = .{ .start = @intCast(start), .len = @intCast(s.path.items.len) } };
    }

    fn dispatch(s: *Glue, p: g.Place, t: ty.Ty, targets: g.Range, otherwise: g.Block, cleanup: bool) !g.Block {
        const d = g.Place.of(try s.temp(t));
        const r = try s.write(d, .{ .discriminant = p });
        return s.block(
            .{ .switch_int = .{
                .value = .{ .copy = d },
                .ty = t,
                .targets = targets,
                .otherwise = otherwise,
                .names = .variants,
            } },
            r,
            cleanup,
        );
    }

    fn cleanupTail(s: *Glue, u: g.Unwind) !?g.Block {
        return switch (u) {
            .cleanup => |b| b,
            .resume_ => try s.block(.unwind_resume, .{}, true),
            .terminate, .unreachable_ => null,
        };
    }

    fn literal(s: *Glue, n: u32) !g.Operand {
        const v = try numbers.integerTerm(s.ts, .usize, n);
        return .{ .constant = .{ .ty = .usize, .value = .{ .term = v } } };
    }

    fn write(s: *Glue, dest: g.Place, value: g.Rvalue) !g.Range {
        const at = s.statements.items.len;
        try s.statements.append(s.a, .{ .assign = .{ .place = dest, .value = value } });
        try s.origins.append(s.a, s.origin);
        return .{ .start = @intCast(at), .len = 1 };
    }

    const Loop = struct { head: g.Block, step: g.Block };

    fn loop(s: *Glue, cursor: g.Place, current: g.Place, len: g.Operand, done: g.Block, cleanup: bool) !Loop {
        // Advance before calling the element destructor. Its unwind edge
        // resumes at the next element even if the first call panics.
        const index: g.Operand = .{ .copy = cursor };
        var step_range = try s.write(current, .{ .use = index });
        _ = try s.write(cursor, .{ .binary = .{ .op = .add, .lhs = index, .rhs = try s.literal(1) } });
        step_range.len = 2;
        const step = try s.block(.unreachable_, step_range, cleanup);
        const more = g.Place.of(try s.temp(.bool));
        const cond = try s.write(more, .{ .binary = .{ .op = .lt, .lhs = index, .rhs = len } });
        const at = s.targets.items.len;
        try s.targets.append(s.a, .{ .value = 1, .block = step });
        const head = try s.block(
            .{ .switch_int = .{
                .value = .{ .copy = more },
                .ty = .bool,
                .targets = .{ .start = @intCast(at), .len = 1 },
                .otherwise = done,
            } },
            cond,
            cleanup,
        );
        return .{ .head = head, .step = step };
    }

    fn arrayLoop(s: *Glue, end: Callee, count: ?ty.Const, tail: Tail) anyerror!Tail {
        const cursor = g.Place.of(try s.temp(.usize));
        const current = g.Place.of(try s.temp(.usize));
        const size = if (count == null) g.Place.of(try s.temp(.usize)) else null;
        const len: g.Operand = if (count) |n|
            .{ .constant = .{ .ty = .usize, .value = .{ .term = n } } }
        else
            .{ .copy = size.? };
        const main = try s.loop(cursor, current, len, tail.target, false);
        const panic = if (try s.cleanupTail(tail.unwind)) |dest| try s.loop(cursor, current, len, dest, true) else null;
        const element = try s.prepend(
            &.{.{ .index = current.local }},
            end,
            .{ .target = main.head, .unwind = if (panic) |u| .{ .cleanup = u.head } else tail.unwind },
            panic != null,
        );
        s.blocks.items[@backingInt(main.step)].terminator = .{ .goto = element.target };
        if (panic) |u| s.blocks.items[@backingInt(u.step)].terminator = .{ .goto = element.unwind.cleanup };
        var init = try s.write(cursor, .{ .use = try s.literal(0) });
        if (size) |dest| {
            // The length of a slice is beside the pointer that reaches it, or what has it as its last field.
            const len_of = s.path.items.len;
            var n = len_of;
            while (n != 0 and s.path.items[n - 1] == .field) n -= 1;
            if (n == 0 or s.path.items[n - 1] != .deref) return error.InvalidUnsizedPlace;
            s.path.items.len = n - 1;
            _ = try s.write(dest, .{ .unary = .{ .op = .ptr_metadata, .value = .{ .copy = try s.place() } } });
            s.path.items.len = len_of;
            init.len = 2;
        }
        return .{ .target = try s.block(.{ .goto = main.head }, init, false), .unwind = tail.unwind };
    }

    fn ladder(s: *Glue, p: Plan, tail: Tail) anyerror!Tail {
        if (p.array) |arr| return s.arrayLoop(arr.end, arr.len, tail);
        const before = p.method != null or p.contents != null;
        const fallback = if (p.tag != null and before) try s.cleanupTail(tail.unwind) else null;
        var normal: g.Range = .{ .start = @intCast(s.targets.items.len) };
        var panic: g.Range = .{};
        if (p.tag != null) {
            for (p.fields, 0..) |field, i| {
                normal.len += @intFromBool(i == 0 or p.fields[i - 1].variant != field.variant);
            }
            panic = .{ .start = normal.start + normal.len, .len = if (fallback != null) normal.len else 0 };
            try s.targets.resize(s.a, panic.start + panic.len);
        }
        var next = tail;
        var slot = normal.len;
        var end = p.fields.len;
        while (end != 0) {
            const v = p.fields[end - 1].variant;
            var branch = tail;
            if (fallback) |target| branch.unwind = .{ .cleanup = target };
            while (end != 0 and p.fields[end - 1].variant == v) {
                end -= 1;
                const field = p.fields[end];
                const steps: []const g.Projection = &.{ .{ .downcast = v }, field.projection };
                const prior = end != 0 and p.fields[end - 1].variant == v;
                branch = try s.prepend(steps[@intFromBool(p.tag == null)..], field.end, branch, before or prior);
            }
            if (p.tag != null) {
                slot -= 1;
                s.targets.items[normal.start + slot] = .{ .value = v, .block = branch.target };
                if (fallback != null) {
                    s.targets.items[panic.start + slot] = .{ .value = v, .block = branch.unwind.cleanup };
                }
            } else next = branch;
        }
        if (p.tag) |tag| {
            const value = try s.place();
            next.target = try s.dispatch(value, tag, normal, tail.target, false);
            if (fallback) |target| next.unwind = .{ .cleanup = try s.dispatch(value, tag, panic, target, true) };
        }
        if (p.method) |method| next = try s.prepend(&.{}, method, next, p.contents != null);
        if (p.contents) |held| {
            const steps = try std.mem.concat(s.a, g.Projection, &.{ held.path, &.{.deref} });
            next = try s.prepend(steps, held.end, next, false);
        }
        return next;
    }
};

const Fixture = struct {
    const query = @import("../types/query.zig");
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
        pub fn callable(_: Q, _: Def) !query.Callable {
            return error.InvalidFixture;
        }

        pub fn coroutine(_: Q, _: Def) !query.Coroutine {
            return error.InvalidFixture;
        }

        variants: bool = false,
        field_ty: ty.Ty,
        ts: ty.Types,

        pub fn node(_: Q, _: Def) @import("../syntax/tree.zig").Node {
            return .{ .stmt_empty = .{} };
        }

        pub fn signature(q: Q, id: Def) !query.Signature {
            const self_ty = try q.ts.make(.{ .param = .{ .index = 0, .name = .empty } });
            const input = if (id == method)
                try q.ts.make(.{ .ref = .{ .ty = self_ty, .region = .re_erased, .mutability = .mut } })
            else
                q.field_ty;
            const terms = try q.ts.list(&.{ .of(.ty, input), .of(.ty, .unit) });
            return .{
                .sig = try q.ts.make(.{ .sig = .{ .tys = terms, .flags = .{}, .abi = .empty } }),
                .regions = 0,
                .has_self = true,
                .constness = .not,
            };
        }

        pub fn lang(_: Q, comptime _: query.LangItem) ?Def {
            return tr;
        }

        pub fn kind(_: Q, id: Def) @import("../names/defs.zig").Kind {
            return if (id == tr) .trait else .assoc_fn;
        }

        pub fn name(_: Q, _: Def) @import("../ids.zig").Symbol {
            return .empty;
        }

        pub fn parent(_: Q, _: Def) ?Def {
            return tr;
        }

        pub fn trait(_: Q, _: Def) !*const query.Trait {
            return comptime &.{ .items = &.{ Def.fromRaw(15), method }, .flags = .{} };
        }

        pub fn impl(_: Q, id: Def) !*const query.Impl {
            if (id == parent_impl) {
                return comptime &.{ .trait = null, .self = .unit, .items = &.{outer}, .has_defaults = false };
            }
            return comptime &.{ .trait = null, .self = .unit, .items = &.{inner}, .has_defaults = false };
        }

        pub fn generics(_: Q, _: Def) !*const query.Generics {
            return comptime &.{
                .parent = null,
                .own = &.{.{ .sort = .ty, .name = .empty, .def = .none }},
                .start = 0,
                .has_self = true,
                .late_regions = 0,
            };
        }

        pub fn adt(q: Q, id: Def) !*const query.Adt {
            if (q.variants and id == root) return comptime &.{ .kind = .enum_, .variants = &.{
                .{
                    .def = Def.fromRaw(13),
                    .constructor = null,
                    .shape = .unit,
                    .fields = &.{},
                    .discriminant = .previous_plus_one,
                },
                .{
                    .def = Def.fromRaw(14),
                    .constructor = null,
                    .shape = .record,
                    .fields = &.{Def.fromRaw(9)},
                    .discriminant = .previous_plus_one,
                },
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

test "rust.mono destructor resolves impl and calls the function of each field on normal and cleanup paths" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const ts: ty.Types = .{ .global = try a.create(ty.Global) };
    try ts.global.init(a);
    const root = try ts.make(.{ .adt = .{ .def = Fixture.root, .args = .no_args } });
    const leaf = try ts.make(.{ .adt = .{ .def = Fixture.leaf, .args = .no_args } });
    const o: Origin = .{
        .place = .{ .buffer = @fromBackingInt(0), .node = @fromBackingInt(0) },
        .token = @fromBackingInt(0),
    };
    const end: g.Block = @fromBackingInt(1);
    const b: g.Body = .{
        .phase = .lowered,
        .owner = Def.fromRaw(12),
        .args = 1,
        .locals = &.{ .{ .ty = .unit, .mutable = true, .origin = o }, .{ .ty = root, .mutable = false, .origin = o } },
        .blocks = &.{
            .{
                .origin = o,
                .statements = .{ .len = 1 },
                .terminator = .{ .drop = .{ .place = .of(@fromBackingInt(1)), .target = end, .unwind = .resume_ } },
            },
            .{ .origin = o, .statements = .{}, .terminator = .return_ },
        },
        .statements = &.{.{ .assign = .{
            .place = .of(.ret),
            .value = .{ .use = .{ .constant = .{ .ty = .unit, .value = .zero_sized } } },
        } }},
        .statement_origins = &.{o},
        .targets = &.{},
        .operands = &.{},
        .projections = &.{},
        .promoted = &.{},
        .asms = &.{},
        .annotations = &.{},
    };
    var solver = Fixture{ .ts = ts, .table = .{ .a = a }, .q = .{ .ts = ts, .field_ty = leaf } };
    const out = try expand(a, ts, &solver, &b, .whole);
    try @import("../flow/validate.zig").validate(&out);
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
            try t.expectEqual(try item(ts, solver.q, leaf, .whole), invoke.callee.constant.ty);
            if (cleanup) try t.expect(invoke.unwind == .terminate);
            const borrow = out.statements[bb.statements.start].assign.value.ref;
            try t.expectEqual(field, out.projection(borrow.place)[0].field.index);
            next = invoke.target.?;
        }
        if (cleanup) {
            try t.expect(out.blocks[@backingInt(next)].terminator == .unwind_resume);
        } else {
            try t.expectEqual(end, next);
        }
    }
    const len = try ts.make(.{ .ct_int = .{ .ty = .usize, .w0 = 100000, .w1 = 0, .w2 = 0, .w3 = 0 } });
    const list = try ts.make(.{ .array = .{ .elem = leaf, .len = len } });
    var many = b;
    many.locals = &.{ b.locals[0], .{ .ty = list, .mutable = false, .origin = o } };
    const repeated = try expand(a, ts, &solver, &many, .whole);
    try @import("../flow/validate.zig").validate(&repeated);
    try t.expect(repeated.blocks.len < 32);
    const head = repeated.blocks[@backingInt(repeated.blocks[0].terminator.goto)].terminator.goto;
    const sw_loop = repeated.blocks[@backingInt(head)].terminator.switch_int;
    const step = repeated.blocks[@backingInt(repeated.targets[sw_loop.targets.start].block)];
    try t.expectEqual(2, step.statements.len);
    const element = repeated.blocks[@backingInt(step.terminator.goto)].terminator.call;
    try t.expectEqual(head, element.target.?);
    try t.expect(repeated.blocks[@backingInt(element.unwind.cleanup)].terminator == .switch_int);
    solver.q.field_ty = leaf;
    solver.q.variants = true;
    const tagged = try expand(a, ts, &solver, &b, .whole);
    try @import("../flow/validate.zig").validate(&tagged);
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
    // A type that contains itself needs one function, which calls itself.
    solver.q.field_ty = root;
    const again = try expand(a, ts, &solver, &b, .whole);
    const field = again.blocks[@backingInt(again.targets[0].block)].terminator.call;
    try t.expectEqual(try item(ts, solver.q, root, .whole), field.callee.constant.ty);
}
