//! Resolve each concrete nominal type once, before emitting storage edges.
const std = @import("std");
const IdMap = @import("../../map.zig").Map;
const types = @import("../../types/mod.zig");
const ty = @import("../../types/ty.zig");
const typed = @import("../../body/typed.zig");
const hir = @import("../../body/hir.zig");
const ids = @import("../../ids.zig");
const g = @import("../graph.zig");
const linear = @import("../linear.zig");
pub const Behavior = enum { copy, move, drop };
pub const Variant = struct { def: ids.Def, tag: ?ty.Ty, elems: ty.List };
const Constructor = struct { index: u32, count: usize, owner: ids.Def, overlay: bool };
pub const Destructors = IdMap(ty.Ty, void);
pub const Facts = struct {
    pub const Linear = linear.Facts;
    cache: ?*types.solve.Cache = null,
    destructors: Destructors = .empty,
    deref: [2]?ids.Def = .{ null, null },
    projected: IdMap(ids.Def, ty.Mutability) = .empty,
    context: ?ty.Ty = null,
    generator: bool = false,
    /// See `check/loans.zig`.
    args: ty.List = .no_args,
    paid: ?*@import("../check/constrain.zig").Paid = null,
    captured: []const typed.Capture = &.{},
    mutable: []const bool = &.{},
    pin: ?ids.Def = null,
    formats: @import("format.zig").Plans = .{},
    linear: linear.Facts = .{},
    /// By expression: the constant for each field that `..` can fill.
    defaults: IdMap(usize, []const ?g.Operand) = .empty,
    /// By expression: the types of the fields that `..base` can fill.
    updates: IdMap(usize, []const ty.Ty) = .empty,
    constructors: IdMap(ids.Def, Constructor) = .empty,
    field_index: IdMap(struct { def: ids.Def, name: ids.Symbol }, u32) = .empty,
    /// The type of an enum's discriminant, for each enum matched or cast.
    tags: IdMap(ty.Ty, ty.Ty) = .empty,
    variants: IdMap(struct { t: ty.Ty, index: u32 }, Variant) = .empty,
    drop_fields: IdMap(ty.Ty, ty.List) = .empty,
    behavior: IdMap(ty.Ty, Behavior) = .empty,
    statics: IdMap(ids.Def, ty.Mutability) = .empty,
    constants: IdMap(ids.Def, void) = .empty,
    /// Borrowed expressions, other than literals, whose value is made once and lives forever.
    promoted: IdMap(hir.Expr, void) = .empty,
    /// The body's own generic arguments, which a `const` block inside it shares.
    generics: ty.List = .no_args,
    floats: IdMap(ids.Symbol, []const u8) = .empty,
    closures: IdMap(ids.Def, usize) = .empty,
    unions: @import("../unions.zig").Facts = .{},
    missing_index: bool = false,
    missing_copy: bool = false,
    missing_drop: bool = false,

    /// Parts that are initialized, moved and dropped one by one.
    pub fn parts(f: *const Facts, ts: ty.Types, t: ty.Ty) ?ty.List {
        return if (ts.tag(t) == .tuple) ts.get(t).tuple.elems else f.drop_fields.get(t);
    }

    pub fn unknown(f: *const Facts, ts: ty.Types, t: ty.Ty) anyerror {
        const flags = ts.flags(t);
        return switch (ts.tag(t)) {
            .adt => if (f.missing_index) error.GapDropImplIndex else if (f.missing_copy) error.GapCopyLangItem else if (f.missing_drop) error.GapDropLangItem else if (flags.has_unevaluated) error.GapUnevaluatedAdt else if (flags.has_alias) error.GapAdtProjection else if (flags.has_param) error.GapGenericCopyProof else error.GapNominalOwnership,
            .alias => switch (ts.get(t).alias.kind) {
                .opaque_ => error.GapOpaqueOwnership,
                .projection => error.GapProjectionOwnership,
                .inherent => error.GapInherentOwnership,
                .free => error.GapAliasOwnership,
            },
            .slice, .dynamic, .foreign => error.GapUnsizedOwnership,
            .coroutine, .coroutine_closure => error.GapCoroutineOwnership,
            .pattern => error.GapPatternOwnership,
            .param => error.GapParameterOwnership,
            .closure => error.GapCaptureOwnership,
            else => error.GapCopyAndDropQuery,
        };
    }

    /// A parameter, a projection that nothing resolves, or a type made of them:
    /// what the caller's bounds do not prove copyable moves, and may owe a drop.
    fn abstract(solver: anytype, v: ty.Ty) !?Behavior {
        const copy = solver.q.lang(.copy) orelse return null;
        return switch ((try solver.require(copy, v)).status) {
            .yes => .copy,
            .no => .drop,
            .ambiguous, .overflow => null,
        };
    }

    /// What a nominal type that is not `Copy` owes when its arguments are still
    /// open. An impl of `Drop` covers every argument, so its presence decides.
    fn generic(f: *Facts, solver: anytype, v: ty.Ty, depth: usize) anyerror!Behavior {
        const ts = solver.ts;
        const info = try solver.q.adt(ts.get(v).adt.def);
        if (info.flags.manually_drop) return .move;
        if (info.flags.owned_box) return .drop;
        var impls = solver.q.implsOf(solver.q.lang(.drop).?, .of(ts, v));
        if (impls.next() != null) {
            try f.destructors.put(solver.table.a, v, {});
            return .drop;
        }
        return switch (info.kind) {
            .struct_ => try f.divide(solver, v, info, depth) orelse .drop,
            .enum_ => .drop,
            // The language drops no field of a union.
            .union_ => .move,
        };
    }

    /// Records the fields that end one by one, and returns the most that one owes.
    fn divide(f: *Facts, solver: anytype, v: ty.Ty, info: anytype, depth: usize) anyerror!?Behavior {
        const ts = solver.ts;
        const fields = info.variants[0].fields;
        const elems = try solver.table.a.alloc(ty.Arg, fields.len);
        var most: Behavior = .move;
        for (fields, elems) |field, *elem| {
            var ft = try types.fold.erase(ts, try types.fold.subst(ts, try solver.q.typeOf(field), ts.get(v).adt.args));
            if (ts.flags(ft).has_alias) {
                var concrete = ft;
                if ((try solver.normalize(&concrete)).status == .yes) ft = concrete;
            }
            const mode = try f.classify(solver, ft, depth + 1) orelse return null;
            if (@backingInt(mode) > @backingInt(most)) most = mode;
            elem.* = .of(.ty, ft);
        }
        if (most == .drop or (comptime @hasField(std.meta.Child(@TypeOf(solver.q)), "db")) and solver.q.db.obligations) try f.drop_fields.put(solver.table.a, v, try ts.list(elems));
        return most;
    }

    // A body can mention types whose storage it never owns. Leave incomplete
    // queries absent so only a use that needs their behavior reports a gap.
    fn classify(f: *Facts, solver: anytype, v: ty.Ty, depth: usize) anyerror!?Behavior {
        if (f.behavior.get(v)) |mode| return mode;
        if (depth >= 64) return null;
        const ts = solver.ts;
        const debts = solver.table.owed.items.len;
        const mode: Behavior = switch (ts.get(v)) {
            .prim, .arbitrary_int, .fn_def, .fn_ptr, .ptr => .copy,
            // The bound can come through a supertrait.
            .param => if (solver.q.lang(.copy) == null) .drop else try abstract(solver, v) orelse return null,
            .ref => |r| if (r.mutability == .mut) .move else .copy,
            inline .pattern, .via => |p| try f.classify(solver, p.ty, depth + 1) orelse return null,
            .tuple => |tuple| blk: {
                var result: Behavior = .copy;
                var complete = true;
                for (ts.items(tuple.elems)) |item| {
                    const field = try f.classify(solver, item.term(), depth + 1) orelse {
                        complete = false;
                        continue;
                    };
                    if (@backingInt(field) > @backingInt(result)) result = field;
                }
                if (!complete) return null;
                break :blk result;
            },
            // Captures by reference are references, so the types say all there is to know.
            .closure => |closure| blk: {
                const captures = try types.fold.erase(ts, try types.fold.subst(ts, (try solver.closure(closure.def)).captures, closure.args));
                var result: Behavior = .copy;
                for (ts.items(captures)) |capture| {
                    const field = try f.classify(solver, capture.term(), depth + 1) orelse return null;
                    if (@backingInt(field) > @backingInt(result)) result = field;
                }
                if (result == .drop) try f.drop_fields.put(solver.table.a, v, captures);
                break :blk result;
            },
            .array => |array| blk: {
                const elem = try f.classify(solver, array.elem, depth + 1) orelse return null;
                if (elem != .drop) break :blk elem;
                const len = ts.get(array.len);
                if (len == .ct_param) break :blk .drop;
                if (ts.flags(array.len).has_unevaluated or ts.flags(array.len).has_alias) {
                    var concrete = v;
                    if ((try solver.normalize(&concrete)).status == .yes and concrete != v) break :blk try f.classify(solver, concrete, depth + 1) orelse return null;
                }
                if (len != .ct_int) return null;
                const n = len.ct_int;
                break :blk if (n.w0 | n.w1 | n.w2 | n.w3 == 0) .move else .drop;
            },
            .alias => |alias| blk: {
                if (alias.kind == .opaque_ or alias.kind == .inherent) return null;
                var concrete = v;
                if ((try solver.normalize(&concrete)).status != .yes) return null;
                if (concrete != v) break :blk try f.classify(solver, concrete, depth + 1) orelse return null;
                if (alias.kind != .projection or !ts.flags(v).has_param) return null;
                break :blk try abstract(solver, v) orelse return null;
            },
            .adt => blk: {
                if (f.missing_index) return null;
                const flags = ts.flags(v);
                if (flags.has_infer or flags.has_placeholder or flags.has_err) return null;
                if (flags.has_alias) {
                    var normalized = v;
                    if ((try solver.normalize(&normalized)).status != .yes) return null;
                    if (normalized != v) break :blk try f.classify(solver, normalized, depth + 1) orelse return null;
                }
                if (flags.has_unevaluated) return null;
                const copy = solver.q.lang(.copy) orelse return null;
                if (solver.q.lang(.drop) == null) return null;
                if (flags.has_param or flags.has_alias) {
                    const mode = try abstract(solver, v) orelse return null;
                    break :blk if (mode == .drop) try f.generic(solver, v, depth) else mode;
                }
                const args = try ts.list(&.{.of(.ty, v)});
                if (try solver.selectImpl(copy, args) != null) break :blk .copy;
                const needs = try types.select.needsDrop(solver, v);
                // A struct that owes a teardown for a field ends field by field too.
                const owes = comptime @hasField(std.meta.Child(@TypeOf(solver.q)), "db");
                if (needs or (owes and solver.q.db.obligations)) {
                    const adt = ts.get(v).adt;
                    const info = try solver.q.adt(adt.def);
                    if (needs and !info.flags.owned_box and try solver.selectImpl(solver.q.lang(.drop).?, args) != null) {
                        try f.destructors.put(solver.table.a, v, {});
                    } else if (info.kind == .struct_ and !info.flags.owned_box and !info.flags.manually_drop) {
                        _ = try f.divide(solver, v, info, depth) orelse return null;
                    }
                }
                break :blk if (needs) .drop else .move;
            },
            else => return null,
        };
        // `impl Copy for S<'static>` copies only some of these values.
        if (mode == .copy and solver.table.owed.items.len != debts) return null;
        try f.behavior.put(solver.table.a, v, mode);
        return mode;
    }
};

// Only an explicit positive bound licenses a copy before monomorphization.
// Region erasure must not turn a lifetime-specific bound into a blanket one.
fn copyBounds(facts: *Facts, a: std.mem.Allocator, ts: ty.Types, q: anytype, owner: ids.Def) !ty.List {
    const copy = q.lang(.copy) orelse return .no_args;
    var preds: std.ArrayList(ty.Arg) = .empty;
    var d = owner;
    for (0..64) |_| {
        for (try q.predicates(d)) |pred| {
            try preds.append(a, .of(.ty, try types.fold.eraseFree(ts, pred)));
            const k = ts.get(pred);
            if (k != .is_trait) continue;
            const bound = k.is_trait;
            if (bound.trait != copy or bound.polarity != .positive or bound.regions != 0) continue;
            const args = ts.items(bound.args);
            if (args.len != 1 or args[0].sort != .ty) return error.GapCopyPredicate;
            const subject = args[0].term();
            if (ts.tag(subject) == .param) try facts.behavior.put(a, subject, .copy);
        }
        d = q.parent(d) orelse break;
        switch (q.kind(d)) {
            // The bound on Self in a default body is implicit.
            .trait => try preds.append(a, .of(.ty, try ts.make(.{ .is_trait = .{ .regions = 0, .trait = d, .args = try types.fold.erase(ts, try q.identity(d)), .polarity = .positive, .constness = .not } }))),
            .impl, .assoc_fn, .fn_ => {},
            else => break,
        }
    } else return error.GapCopyPredicateDepth;
    return ts.list(preds.items);
}

pub fn collect(a: std.mem.Allocator, ts: ty.Types, q: anytype, cache: *types.solve.Cache, h: *const hir.Body, t: *const typed.Typed, output: ty.Ty) !Facts {
    var facts: Facts = .{ .cache = cache, .args = t.args, .missing_index = !q.db.indexed, .missing_copy = q.lang(.copy) == null, .missing_drop = q.lang(.drop) == null };
    var table = types.infer.Table.init(a, ts);
    table.erased = true;
    var solver = types.solve.Solver(@TypeOf(q)).init(q, &table, cache, .no_args);
    const columns = [_][]const ty.Ty{ &.{output}, t.local_ty, t.expr_ty, t.pat_ty };
    scan: for (columns) |col| for (col) |v| {
        if (ts.flags(v).has_param) {
            solver.env = try copyBounds(&facts, a, ts, q, h.owner);
            break :scan;
        }
    };
    // The solver asks the closure's own item for any other closure.
    for (t.closures, 0..) |closure, index| {
        try facts.closures.put(a, closure.def, index);
        try table.recordClosure(closure);
    }
    for (columns) |col| for (col) |v| {
        _ = try facts.classify(&solver, v, 0);
    };
    for (t.closures) |closure| for (closure.captures) |capture| {
        _ = try facts.classify(&solver, capture.ty, 0);
    };
    for (h.exprs, 0..) |node, i| if (node == .closure and ts.tag(t.expr_ty[i]) == .coroutine) {
        switch (node.closure.kind) {
            .async_block, .gen_block => {
                if (facts.mutable.len == 0 and h.locals.len != 0) {
                    const mutable = try a.alloc(bool, h.locals.len);
                    @memset(mutable, false);
                    for (h.pats) |p| if (p == .bind) {
                        mutable[@backingInt(p.bind.local)] = p.bind.mode.is_mut;
                    };
                    facts.mutable = mutable;
                }
                try facts.behavior.put(a, t.expr_ty[i], .move);
            },
            else => return error.GapCoroutineKind,
        }
    };
    for (h.exprs, 0..) |node, i| if (node == .format) {
        const plan = try facts.formats.collect(a, ts, q, t, i, node.format);
        _ = try facts.classify(&solver, plan.array, 0);
    };
    for (t.adjusts) |adj| {
        if (adj.kind != .deref) continue;
        const mut = adj.kind.deref orelse continue;
        const slot = &facts.deref[@backingInt(mut)];
        if (slot.* == null) slot.* = try @import("adjust.zig").method(ts, q, mut);
    }
    for (h.exprs, t.resolution) |node, res| {
        if (node != .call or res != .item or q.kind(res.item.def) != .assoc_fn) continue;
        const args = ts.items(res.item.args);
        if (args.len != 2 or args[1].sort != .ty or ts.tag(args[1].term()) != .tuple) continue;
        _ = try facts.classify(&solver, args[1].term(), 0);
    }
    var indexed: IdMap(ids.Def, void) = .empty;
    for (h.exprs, t.expr_ty, t.resolution, 0..) |node, value, res, i| {
        if (res != .item) continue;
        if (node == .index or (node == .unary and node.unary.op == .deref)) {
            const slot = try facts.projected.getOrPut(a, res.item.def);
            if (slot.found_existing) continue;
            const sig = try q.signature(res.item.def);
            const terms = ts.items(ts.get(sig.sig).sig.tys);
            if (terms.len < 2) return error.GapOperatorSignature;
            const out = ts.get(terms[terms.len - 1].term());
            if (out != .ref) return error.GapOperatorResult;
            slot.value_ptr.* = out.ref.mutability;
            continue;
        }
        if (node != .struct_ and node != .path) continue;
        const owner = if (node == .struct_) blk: {
            const k = ts.get(value);
            if (k != .adt) return error.GapRecordType;
            if (node.struct_.base == .value) {
                const fields = (try q.adt(k.adt.def)).variants[0].fields;
                const row = try a.alloc(ty.Ty, fields.len);
                for (fields, row) |field, *ft| {
                    ft.* = try types.fold.erase(ts, try types.fold.subst(ts, try q.typeOf(field), k.adt.args));
                    if (ts.flags(ft.*).has_alias) _ = try solver.normalize(ft);
                    _ = try facts.classify(&solver, ft.*, 0);
                }
                try facts.updates.put(a, i, row);
            }
            if (node.struct_.base == .rest) {
                const fields = (try q.adt(k.adt.def)).variants[0].fields;
                const row = try a.alloc(?g.Operand, fields.len);
                for (fields, row) |field, *op| op.* = if (try @import("../../body/check/expected.zig").default(q, field)) |d| .{ .constant = .{
                    .ty = try types.fold.erase(ts, try types.fold.subst(ts, try q.typeOf(field), k.adt.args)),
                    .value = .{ .item = .{ .def = d, .args = k.adt.args } },
                } } else null;
                try facts.defaults.put(a, i, row);
            }
            break :blk k.adt.def;
        } else blk: {
            if (q.kind(res.item.def) != .constructor) continue;
            const parent = q.parent(res.item.def) orelse return error.GapConstructorOwner;
            break :blk if (q.kind(parent) == .variant) q.parent(parent) orelse return error.GapConstructorOwner else parent;
        };
        if ((try indexed.getOrPut(a, owner)).found_existing) continue;
        const info = try q.adt(owner);
        for (info.variants, 0..) |v, n| {
            const entry: Constructor = .{ .index = @intCast(n), .count = v.fields.len, .owner = owner, .overlay = info.kind == .union_ };
            try facts.constructors.put(a, v.def, entry);
            if (v.constructor) |ctor| try facts.constructors.put(a, ctor, entry);
            if (v.shape == .record) for (v.fields, 0..) |field, j| {
                try facts.field_index.put(a, .{ .def = v.def, .name = q.name(field) }, @intCast(j));
            };
        }
    }
    for (t.pat_derefs) |chain| for (try facts.unions.collect(a, q, &solver, chain)) |arg| {
        _ = try facts.classify(&solver, arg.term(), 0);
    };
    for (h.exprs) |node| {
        if (node != .cast) continue;
        const from = t.expr_ty[@backingInt(node.cast.value)];
        if (ts.tag(from) != .adt) continue;
        const info = try q.adt(ts.get(from).adt.def);
        if (info.kind == .enum_) try facts.tags.put(a, from, .prim(info.repr.int orelse .isize));
    }
    for (t.pat_resolution, t.pat_ty) |res, value| {
        if (res != .variant) continue;
        const k = ts.get(value);
        if (k != .adt) return error.GapVariantType;
        const slot = try facts.variants.getOrPut(a, .{ .t = value, .index = res.variant });
        if (slot.found_existing) continue;
        const info = try q.adt(k.adt.def);
        if (info.kind == .union_ or res.variant >= info.variants.len) return error.GapVariantPattern;
        const tag = try facts.tags.getOrPut(a, value);
        if (!tag.found_existing) {
            tag.value_ptr.* = .prim(info.repr.int orelse .isize);
        }
        const variant = info.variants[res.variant];
        const fields = variant.fields;
        if (variant.shape == .record) {
            for (fields, 0..) |field, index| try facts.field_index.put(a, .{ .def = variant.def, .name = q.name(field) }, @intCast(index));
        }
        const elems = try a.alloc(ty.Arg, fields.len);
        for (fields, elems) |field, *elem| {
            const ft = try types.fold.erase(ts, try types.fold.subst(ts, try q.typeOf(field), k.adt.args));
            _ = try facts.classify(&solver, ft, 0);
            elem.* = .of(.ty, ft);
        }
        slot.value_ptr.* = .{ .def = variant.def, .tag = if (info.kind == .enum_) tag.value_ptr.* else null, .elems = try ts.list(elems) };
    }
    for (t.adjusts) |adj| _ = try facts.classify(&solver, adj.target, 0);
    for (h.exprs) |node| if (node == .const_block) {
        facts.generics = try types.fold.erase(ts, try q.identity(h.owner));
        break;
    };
    for (h.exprs) |node| if (node == .lit and node.lit == .float) {
        const sym = node.lit.float.text;
        const entry = try facts.floats.getOrPut(a, sym);
        if (!entry.found_existing) entry.value_ptr.* = q.text(sym);
    };
    for (t.resolution) |r| if (r == .item) switch (q.kind(r.item.def)) {
        .static => {
            // A borrow of it does not live forever.
            if (@import("../../items/data.zig").hasAttribute(q, r.item.def, "thread_local")) return error.GapThreadLocal;
            const node = q.node(r.item.def);
            if (node != .item_static) return error.GapStaticOrigin;
            try facts.statics.put(a, r.item.def, if (node.item_static.flags.is_mut) .mut else .not);
        },
        .const_, .assoc_const => try facts.constants.put(a, r.item.def, {}),
        else => {},
    };
    for (h.exprs) |node| {
        if (node != .borrow or node.borrow.raw) continue;
        const e = node.borrow.value;
        const empty = h.exprs[@backingInt(e)] == .array and h.exprs[@backingInt(e)].array.len == 0;
        if (node.borrow.mutability == .mut and !empty) continue;
        if (h.exprs[@backingInt(e)] == .lit or !constant(&facts, ts, h, t, e)) continue;
        if (try inert(&facts, &solver, h, t, e)) try facts.promoted.put(a, e, {});
    }
    facts.linear = try .collect(&solver, &facts.behavior, t.resolution, h.owner, output, t.local_ty);
    return facts;
}

/// Whether a value is made of literals and constants alone, so that making it
/// cannot fail and depends on nothing around it.
fn constant(facts: *const Facts, ts: ty.Types, h: *const hir.Body, t: *const typed.Typed, e: hir.Expr) bool {
    const i = @backingInt(e);
    const item: ?ids.Def = if (t.resolution[i] == .item) t.resolution[i].item.def else null;
    for (t.adjusts[t.adjust_at[i]..t.adjust_at[i + 1]]) |x| switch (x.kind) {
        .reify_fn, .unsafe_fn => return h.exprs[i] == .path,
        .deref => |via| if (via != null) return false,
        .borrow => |b| if (b.mutability == .mut) return false,
        .unsize => {},
        else => return false,
    };
    const list = switch (h.exprs[i]) {
        .lit => return true,
        .path => {
            if (facts.constructors.contains(item orelse return false)) return true;
            if (!facts.constants.contains(item.?)) return false;
            // The checker does not relate a promoted value to the regions of a constant's arguments.
            for (ts.items(t.resolution[i].item.args)) |arg| {
                if ((@import("../../body/check/closure.zig").erasedRegions(ts, arg.term()) catch 1) != 0) return false;
            }
            return true;
        },
        .unary => |u| return item == null and u.op == .neg and h.exprs[@backingInt(u.value)] == .lit and constant(facts, ts, h, t, u.value),
        .repeat => |r| return constant(facts, ts, h, t, r.value),
        .borrow => |b| return !b.raw and b.mutability == .not and constant(facts, ts, h, t, b.value),
        .array, .tuple => |r| h.list(r),
        .call => |c| blk: {
            const at = @backingInt(c.callee);
            if (h.exprs[at] != .path or t.resolution[at] != .item or !facts.constructors.contains(t.resolution[at].item.def)) return false;
            break :blk h.list(c.args);
        },
        .struct_ => |x| {
            const ctor = facts.constructors.get(item orelse return false) orelse return false;
            if (x.base != .none or ctor.overlay) return false;
            for (h.list(x.fields)) |f| if (!constant(facts, ts, h, t, f.value)) return false;
            return true;
        },
        else => return false,
    };
    for (list) |x| if (!constant(facts, ts, h, t, x)) return false;
    return true;
}

/// Whether this value owes no drop and holds nothing that a shared reference can write.
fn inert(facts: *Facts, solver: anytype, h: *const hir.Body, t: *const typed.Typed, e: hir.Expr) anyerror!bool {
    const i = @backingInt(e);
    switch (h.exprs[i]) {
        .array, .tuple => |r| {
            for (h.list(r)) |x| if (!try inert(facts, solver, h, t, x)) return false;
            return true;
        },
        else => {},
    }
    const v = t.expr_ty[i];
    const mode = try facts.classify(solver, v, 0);
    if (mode != null and mode != .drop and try frozen(solver, v)) return true;
    // A variant without fields holds nothing, whatever the others hold.
    return h.exprs[i] == .path and t.resolution[i] == .item and facts.constructors.contains(t.resolution[i].item.def) and solver.ts.tag(v) == .adt and !facts.destructors.contains(v);
}

/// No write can go through a shared reference to a value of this type.
fn frozen(solver: anytype, v: ty.Ty) !bool {
    if (solver.ts.tag(v) == .prim) return true;
    const lang = solver.q.lang(.freeze) orelse return solver.q.lang(.unsafe_cell) == null;
    return (try solver.require(lang, v)).status == .yes;
}

pub fn arguments(s: anytype, exprs: []const hir.Expr) anyerror!g.Range {
    return evaluate(s, exprs, null);
}

pub fn operands(s: anytype, r: hir.Range(hir.Expr), receiver: ?hir.Expr) anyerror!g.Range {
    return evaluate(s, s.h.list(r), receiver);
}

/// A closure takes its arguments as they are written. A method of the
/// `Fn` family takes them in one tuple.
pub fn indirect(s: anytype, callee: hir.Expr, args: hir.Range(hir.Expr), res: typed.Resolution, o: hir.Origin) anyerror!struct { g.Operand, g.Range } {
    if (res != .item) return error.GapIndirectCall;
    const item = res.item;
    const ft = try s.ts.make(.{ .fn_def = .{ .def = item.def, .args = item.args } });
    const method: g.Operand = .{ .constant = .{ .ty = ft, .value = .zero_sized } };
    // The callee's type cannot tell: an instance knows which closure a parameter stands for.
    const receiver = s.ts.get(s.result(callee));
    const value = if (receiver == .ref) s.ts.get(receiver.ref.ty) else receiver;
    if (value == .closure and value.closure.def == item.def)
        return .{ method, try operands(s, args, callee) };
    const at = std.math.cast(u32, s.operands.items.len) orelse return error.TooManyOperands;
    _ = try s.operands.addManyAsSlice(s.a, 2);
    const self = try s.operand(callee);
    const input = s.ts.items(item.args)[1].term();
    const packed_args: g.Operand = if (input == ty.Ty.unit) .{ .constant = .{ .ty = .unit, .value = .zero_sized } } else blk: {
        const fields = try operands(s, args, null);
        const tuple = try s.temp(input, o);
        try s.assign(tuple, .{ .aggregate = .{ .kind = .tuple, .fields = fields } }, o);
        break :blk try s.read(input, tuple);
    };
    s.operands.items[at..][0..2].* = .{ self, packed_args };
    return .{ method, .{ .start = at, .len = 2 } };
}

fn evaluate(s: anytype, exprs: []const hir.Expr, receiver: ?hir.Expr) anyerror!g.Range {
    const at = std.math.cast(u32, s.operands.items.len) orelse return error.TooManyOperands;
    const count = try std.math.add(u32, @intCast(exprs.len), @intFromBool(receiver != null));
    _ = try s.operands.addManyAsSlice(s.a, count);
    if (receiver) |e| {
        const v = try s.operand(e);
        s.operands.items[at] = v;
    }
    for (exprs, at + @as(usize, @intFromBool(receiver != null))..) |e, i| {
        const v = try s.operand(e);
        s.operands.items[i] = v;
    }
    return .{ .start = at, .len = count };
}

pub fn construct(s: anytype, i: usize, dest: g.Place) anyerror!bool {
    const node = s.h.exprs[i];
    const index = if (node == .call) @backingInt(node.call.callee) else i;
    const res = s.t.resolution[index];
    if (res != .item) return false;
    const item = res.item.def;
    const ctor = s.facts.constructors.get(item) orelse return false;
    const t = s.ts.get(s.t.expr_ty[i]);
    if (t != .adt) return false;
    if (t.adt.def != ctor.owner) return error.GapConstructorOwner;
    var active: ?u32 = null;
    const fields: g.Range = switch (node) {
        .path => .{},
        .call => blk: {
            if (s.h.exprs[index] != .path or s.t.adjust_at[index] != s.t.adjust_at[index + 1]) return error.GapAdjustedConstructor;
            break :blk try operands(s, node.call.args, null);
        },
        .struct_ => |x| blk: {
            if (ctor.overlay) {
                const list = s.h.list(x.fields);
                if (list.len != 1 or x.base != .none) return error.InvalidUnion;
                active = s.facts.field_index.get(.{ .def = item, .name = list[0].name }) orelse return error.GapRecordField;
                const value = try s.operand(list[0].value);
                try s.operands.append(s.a, value);
                break :blk .{ .start = @intCast(s.operands.items.len - 1), .len = 1 };
            }
            const at = std.math.cast(u32, s.operands.items.len) orelse return error.TooManyOperands;
            const count: u32 = if (x.base != .none) @intCast(ctor.count) else x.fields.len;
            _ = try std.math.add(u32, at, count);
            const slots = try s.operands.addManyAsSlice(s.a, count);
            if (x.base == .rest) for (s.facts.defaults.get(i) orelse return error.MissingDefaultFields, slots) |op, *slot| {
                if (op) |v| slot.* = v;
            };
            // Evaluate in source order, but lay out operands in declaration order.
            for (s.h.list(x.fields)) |field| {
                const j = s.facts.field_index.get(.{ .def = item, .name = field.name }) orelse return error.GapRecordField;
                if (j >= count) return error.InvalidRecordField;
                const value = try s.operand(field.value);
                s.operands.items[at + j] = value;
            }
            if (x.base == .value) {
                const row = s.facts.updates.get(i) orelse return error.GapRecordUpdate;
                const written = try s.a.alloc(bool, row.len);
                @memset(written, false);
                for (s.h.list(x.fields)) |field| written[s.facts.field_index.get(.{ .def = item, .name = field.name }).?] = true;
                const base = try @import("adjust.zig").borrowed(s, x.base.value);
                for (row, written, 0..) |ft, done, j| if (!done) {
                    const value = try s.read(ft, try s.project(base, .{ .field = .{ .index = @intCast(j), .ty = ft } }));
                    s.operands.items[at + j] = value;
                };
            }
            break :blk .{ .start = at, .len = count };
        },
        else => return false,
    };
    if (active == null and fields.len != ctor.count) return error.GapConstructorArity;
    const kind: g.Aggregate = .{ .adt = .{ .def = ctor.owner, .args = t.adt.args, .variant = ctor.index, .active_field = active } };
    try s.assign(dest, .{ .aggregate = .{ .kind = kind, .fields = fields } }, s.h.expr_origins[i]);
    return true;
}

pub fn projectedPlace(s: anytype, i: usize, exprs: []const hir.Expr) anyerror!g.Place {
    const item = s.t.resolution[i].item;
    const mut = s.facts.projected.get(item.def) orelse return error.GapOperatorSignature;
    const reference = try s.ts.make(.{ .ref = .{ .region = .re_erased, .mutability = mut, .ty = s.t.expr_ty[i] } });
    const result = try s.temp(reference, s.h.expr_origins[i]);
    try s.dispatch(i, result, try arguments(s, exprs));
    return s.project(result, .deref);
}

test "rust.flow overloaded index returns a borrowed place and assignment reserves the receiver" {
    const rust = @import("../../mod.zig");
    const Fixture = struct {
        fn read(_: std.mem.Allocator, _: []const u8) anyerror![]const u8 {
            return
            \\fn f<T:C>(mut x:V,y:T)->u32 { let _p=(y,y); x+=1u32; x[0u32] }
            \\#[lang="sized"] trait S {}
            \\#[lang="copy"] trait C {}
            \\#[lang="drop"] trait D {}
            \\#[lang="add_assign"] trait B<R> { fn add_assign(&mut self, r:R); }
            \\#[lang="index"] trait I<R> { fn index(&self, r:R)->&u32; }
            \\struct V(u32);
            \\impl B<u32> for V { fn add_assign(&mut self,r:u32) {self.0+=r;} }
            \\impl I<u32> for V { fn index(&self,i:u32)->&u32 {&self.0} }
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
    const names = try rust.names.build(a, .{ .symbols = symbols, .id = @fromBackingInt(0), .name = "sample", .file = "flow.rs", .read = Fixture.read, .edition = .rust2024 });
    var db = try rust.items.Database(rust.names.Crate).init(a, symbols, ts.global, &.{&names}, &.{names.rows.len}, 1);
    var q = db.worker(a, 0);
    try q.buildIndex();
    const h = try rust.body.lower(a, &names, names.children(names.table.root)[0], symbols);
    const checked = try rust.body.check(a, ts, &q, &h, .rust2024);
    var cache: types.solve.Cache = .{};
    const facts = try collect(a, ts, &q, &cache, &h, &checked, .prim(.u32));
    const built = try @import("mod.zig").withFacts(a, ts, &h, &checked, .prim(.u32), .rust2024, true, facts);
    const out = try @import("../mod.zig").runWithItems(a, ts, &q, &cache, &h, &checked, .prim(.u32), .rust2024, true);
    try std.testing.expect(out == .body);
    var calls: usize = 0;
    for (out.body.blocks) |block| {
        if (block.terminator == .call) calls += 1;
    }
    try std.testing.expectEqual(2, calls);
    for (built.statements) |st| {
        if (st == .assign and st.assign.value == .ref and st.assign.value.ref.kind == .two_phase) return;
    }
    return error.MissingReservation;
}
