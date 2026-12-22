//! Code generation queries. Arguments are interned, including the method's own suffix.
const std = @import("std");
const IdMap = @import("../map.zig").Map;
const ids = @import("../ids.zig");
const query = @import("query.zig");
const defs = @import("../names/defs.zig");
const ty = @import("ty.zig");
const fold = @import("fold.zig");
const Def = ids.Def;
const Term = ty.Term;
const A = std.mem.Allocator;

pub const Instance = struct { def: Def, args: Term };

fn join(a: A, ts: ty.Types, prefix: []const ty.Arg, suffix: []const ty.Arg) !Term {
    var buf: [16]ty.Arg = undefined;
    const n = prefix.len + suffix.len;
    const args = if (n <= buf.len) buf[0..n] else try a.alloc(ty.Arg, n);
    defer if (n > buf.len) a.free(args);
    @memcpy(args[0..prefix.len], prefix);
    @memcpy(args[prefix.len..], suffix);
    return ts.list(args);
}

pub fn resolveInstance(s: anytype, method: Def, args: Term) !Instance {
    const ts = s.ts;
    const f = ts.flags(args);
    if (f.has_infer or f.has_param or f.has_placeholder or f.has_err or f.outer != 0)
        return error.NonConcreteInstance;
    const parent = s.q.parent(method) orelse return error.NotTraitMethod;
    if (s.q.kind(parent) != .trait or (s.q.kind(method) != .assoc_fn and s.q.kind(method) != .assoc_const)) return error.NotTraitMethod;
    const n = (try s.q.generics(parent)).count();
    const all = ts.items(args);
    if (n == 0 or n > all.len or all.len != (try s.q.generics(method)).count()) return error.InstanceArity;
    if (ts.tag(all[0].term()) == .dynamic) return error.VirtualDispatch;
    const trait_args = try ts.list(all[0..n]);
    const chosen = try s.selectImpl(parent, trait_args) orelse {
        if (comptime !@hasDecl(std.meta.Child(@TypeOf(s)), "traitGoal")) return error.NoImplementingItem;
        // The language implements the trait, so its own body is the only one.
        const given = switch (s.q.node(method)) {
            .item_fn => |x| x.body != .none,
            .item_const => |x| x.value != .none,
            else => false,
        };
        if (!given) return error.NoImplementingItem;
        if ((try s.prove(try s.traitGoal(parent, trait_args))).status != .yes) return error.NoImplementingItem;
        return .{ .def = method, .args = args };
    };
    const impl = try s.q.impl(chosen.def);
    if (impl.provides(s.q, method)) |id| {
        return .{ .def = id, .args = try join(s.table.a, ts, ts.items(chosen.args), all[n..]) };
    }
    if (comptime @hasDecl(std.meta.Child(@TypeOf(s)), "inherited")) if (try s.inherited(parent, trait_args, chosen.def, method)) |from| {
        return .{ .def = from.def, .args = try join(s.table.a, ts, ts.items(from.args), all[n..]) };
    };
    return .{ .def = method, .args = args };
}

pub const Slot = union(enum) {
    drop,
    size,
    alignment,
    method: Instance,
    super_vptr: Instance,
};

/// The caller owns the slots. Method arguments still contain the object as Self.
pub fn vtable(s: anytype, object: Term) ![]Slot {
    const d = switch (s.ts.get(object)) {
        .dynamic => |d| d,
        else => return error.ExpectedObject,
    };
    const a = s.table.a;
    // Every `for<'a>` of the object shares one table.
    const erased = try a.alloc(ty.Arg, d.regions);
    defer a.free(erased);
    @memset(erased, .of(.region, .re_erased));
    const preds = if (d.regions == 0) d.preds else try fold.open(s.ts, d.preds, try s.ts.list(erased));
    var b: Builder = .{ .a = a };
    defer b.visited.deinit(a);
    errdefer b.slots.deinit(a);
    try b.slots.appendSlice(a, &.{ .drop, .size, .alignment });
    var principal = false;
    for (s.ts.items(preds)) |pred| {
        switch (s.ts.get(pred.term())) {
            .exists_trait => |p| {
                if (principal) return error.MultiplePrincipalTraits;
                principal = true;
                const args = try join(a, s.ts, &.{.of(.ty, object)}, s.ts.items(p.args));
                try b.segment(s, .{ .def = p.trait, .args = args }, false, 0);
            },
            .exists_auto, .exists_projection => {},
            else => return error.InvalidObjectPredicate,
        }
    }
    return b.slots.toOwnedSlice(a);
}

const Builder = struct {
    a: A,
    slots: std.ArrayList(Slot) = .empty,
    visited: IdMap(Instance, bool) = .empty,

    fn segment(b: *Builder, s: anytype, tr: Instance, vptr: bool, depth: usize) anyerror!void {
        if (depth >= 128) return error.VtableOverflow;
        const entry = try b.visited.getOrPut(b.a, tr);
        if (entry.found_existing) {
            if (!entry.value_ptr.*) return error.SupertraitCycle;
            return;
        }
        entry.value_ptr.* = false;
        // Only the first supertrait shares its complete prefix with this table.
        var later = false;
        for (try s.q.superPredicates(tr.def)) |pred| {
            const p = switch (s.ts.get(try fold.subst(s.ts, pred, tr.args))) {
                .is_trait => |p| p,
                .outlives_ty, .outlives_region, .is_projection => continue,
                else => return error.InvalidSuperPredicate,
            };
            if (p.polarity != .positive or p.regions != 0) return error.UnsupportedSupertrait;
            if (p.trait == s.q.lang(.meta_sized) or p.trait == s.q.lang(.pointee_sized)) continue;
            if (p.trait == s.q.lang(.sized)) return error.NonDispatchableTrait;
            try b.segment(s, .{ .def = p.trait, .args = p.args }, later, depth + 1);
            later = true;
        }
        for ((try s.q.trait(tr.def)).items) |item| {
            if (s.q.kind(item) != .assoc_fn or try sizedOnly(s, item)) continue;
            const sig = try s.q.signature(item);
            if (!sig.has_self or sig.is_async) return error.NonDispatchableMethod;
            for ((try s.q.generics(item)).own) |param| {
                if (param.sort != .region) return error.GenericObjectMethod;
            }
            try b.slots.append(b.a, .{ .method = .{ .def = item, .args = tr.args } });
        }
        if (vptr) try b.slots.append(b.a, .{ .super_vptr = tr });
        b.visited.getPtr(tr).?.* = true;
    }

    fn sizedOnly(s: anytype, item: Def) !bool {
        const sized = s.q.lang(.sized) orelse return false;
        for (try s.q.predicates(item)) |pred| {
            const p = switch (s.ts.get(pred)) {
                .is_trait => |p| p,
                else => continue,
            };
            if (p.trait != sized or p.polarity != .positive) continue;
            const args = s.ts.items(p.args);
            if (args.len == 1) switch (s.ts.get(args[0].term())) {
                .param => |param| if (param.index == 0) return true,
                else => {},
            };
        }
        return false;
    }
};

pub fn needsDrop(s: anytype, t: Term) !bool {
    var seen: IdMap(Term, bool) = .empty;
    defer seen.deinit(s.table.a);
    return dropInner(s, t, &seen, 0);
}

fn dropInner(s: anytype, t: Term, seen: *IdMap(Term, bool), depth: usize) anyerror!bool {
    if (depth >= 128) return error.DropOverflow;
    const ts = s.ts;
    switch (ts.get(t)) {
        .prim, .arbitrary_int, .fn_def, .fn_ptr, .ptr, .ref, .foreign => return false,
        .dynamic => return true,
        .array => |arr| {
            // Elements without a destructor settle an array of any length.
            const known = ts.get(arr.len);
            if (known == .ct_int and known.ct_int.w0 | known.ct_int.w1 | known.ct_int.w2 | known.ct_int.w3 == 0) return false;
            if (!try dropInner(s, arr.elem, seen, depth + 1)) return false;
            return if (known == .ct_int) true else error.UnknownArrayLength;
        },
        .slice => |slice| return dropInner(s, slice.elem, seen, depth + 1),
        inline .pattern, .via => |p| return dropInner(s, p.ty, seen, depth + 1),
        .tuple, .closure, .coroutine_closure, .coroutine, .adt => {},
        .alias => {
            if (comptime !@hasDecl(@TypeOf(s.*), "normalize")) return error.UnnormalizedDropType;
            var concrete = t;
            if ((try s.normalize(&concrete)).status != .yes) return error.UnnormalizedDropType;
            if (concrete == t) return if (ts.get(t).alias.kind == .opaque_) true else error.UnnormalizedDropType;
            return dropInner(s, concrete, seen, depth + 1);
        },
        else => return error.NonConcreteDropType,
    }
    const entry = try seen.getOrPut(s.table.a, t);
    if (entry.found_existing) {
        if (!entry.value_ptr.*) return error.RecursiveDropType;
        return false;
    }
    entry.value_ptr.* = false;
    switch (ts.get(t)) {
        .adt => |adt| {
            const info = try s.q.adt(adt.def);
            if (info.flags.manually_drop) {
                entry.value_ptr.* = true;
                return false;
            }
            if (s.q.lang(.drop)) |tr| {
                if (try s.selectImpl(tr, try ts.list(&.{.of(.ty, t)})) != null) return true;
            }
            if (info.kind != .union_) for (info.variants) |variant| {
                for (variant.fields) |field| {
                    const ft = try fold.subst(ts, try s.q.typeOf(field), adt.args);
                    if (try dropInner(s, ft, seen, depth + 1)) return true;
                }
            };
        },
        .tuple => |tuple| {
            for (ts.items(tuple.elems)) |elem| {
                if (try dropInner(s, elem.term(), seen, depth + 1)) return true;
            }
        },
        inline .closure, .coroutine_closure, .coroutine => |c, tag| {
            const fields = if (tag == .coroutine) (try s.q.coroutine(c.def)).fields else (try s.q.callable(c.def)).captures;
            for (ts.items(try fold.subst(ts, fields, c.args))) |field| {
                if (try dropInner(s, field.term(), seen, depth + 1)) return true;
            }
        },
        else => unreachable,
    }
    seen.getPtr(t).?.* = true;
    return false;
}

const Fixture = struct {
    const tr = Def.fromRaw(1);
    const method = Def.fromRaw(2);
    const override = Def.fromRaw(3);
    const destructor = Def.fromRaw(4);
    const droppable = Def.fromRaw(5);

    ts: ty.Types,
    table: struct { a: A },
    q: Q,
    chosen: Instance,

    fn selectImpl(s: *@This(), id: Def, args: Term) !?Instance {
        if (id == destructor and s.ts.get(s.ts.items(args)[0].term()).adt.def != droppable) return null;
        return s.chosen;
    }

    const Q = struct {
        supers: []const Term,
        ty_of: Term,
        pub fn kind(_: Q, id: Def) defs.Kind {
            return if (id == method or id == override) .assoc_fn else .trait;
        }
        pub fn name(_: Q, _: Def) ids.Symbol {
            return .empty;
        }
        fn parent(_: Q, _: Def) ?Def {
            return tr;
        }
        fn impl(_: Q, _: Def) !*const query.Impl {
            return &.{ .trait = null, .self = .unit, .items = &.{override}, .has_defaults = false };
        }
        const p: query.Generics.Param = .{ .sort = .ty, .name = .empty, .def = .none };
        const g: query.Generics = .{ .parent = null, .start = 0, .own = &.{p}, .has_self = true, .late_regions = 0 };
        fn generics(_: Q, id: Def) !*const query.Generics {
            if (id == method) return &.{ .parent = &g, .start = 1, .own = &.{p}, .has_self = true, .late_regions = 0 };
            if (id == override) return &.{ .parent = &g, .start = 1, .own = &.{}, .has_self = true, .late_regions = 0 };
            return &g;
        }
        fn trait(_: Q, id: Def) !*const query.Trait {
            if (id == tr) return &.{ .items = &.{}, .flags = .{} };
            return &.{ .items = &.{override}, .flags = .{} };
        }
        fn lang(_: Q, comptime l: query.LangItem) ?Def {
            return if (l == .drop) destructor else null;
        }
        fn superPredicates(q: Q, id: Def) ![]const Term {
            return if (id == tr) q.supers else &.{};
        }
        fn predicates(_: Q, _: Def) ![]const Term {
            return &.{};
        }
        fn signature(_: Q, _: Def) !query.Signature {
            return .{ .regions = 0, .sig = .unit, .constness = .not, .has_self = true };
        }
        fn adt(_: Q, _: Def) !*const query.Adt {
            return &.{ .kind = .struct_, .repr = .{}, .variants = &.{.{ .def = .none, .constructor = null, .shape = .tuple, .fields = &.{.none}, .discriminant = .previous_plus_one }} };
        }
        fn typeOf(q: Q, _: Def) !Term {
            return q.ty_of;
        }
        fn callable(_: Q, _: Def) !query.Callable {
            return error.Reported;
        }
        fn coroutine(_: Q, _: Def) !query.Coroutine {
            return error.Reported;
        }
    };
};

test "rust.types select method suffix, supertrait slots and transitive drop" {
    const t = std.testing;
    const global = try t.allocator.create(ty.Global);
    defer t.allocator.destroy(global);
    try global.init(t.allocator);
    defer global.deinit();
    const ts: ty.Types = .{ .global = global };
    const param = try ts.make(.{ .param = .{ .index = 0, .name = .empty } });
    const self = try ts.list(&.{.of(.ty, param)});
    var supers: [2]Term = undefined;
    for (&supers, 6..) |*p, i| p.* = try ts.make(.{ .is_trait = .{ .args = self, .trait = Def.fromRaw(@intCast(i)), .polarity = .positive, .constness = .not, .regions = 0 } });
    const prefix = try ts.list(&.{.of(.ty, .bool)});
    var s: Fixture = .{ .ts = ts, .table = .{ .a = t.allocator }, .q = .{ .supers = &supers, .ty_of = param }, .chosen = .{ .def = .none, .args = prefix } };
    const leaf = try ts.make(.{ .adt = .{ .def = Fixture.droppable, .args = prefix } });
    const args = try ts.list(&.{ .of(.ty, leaf), .of(.ty, .i32) });
    const instance = try resolveInstance(&s, Fixture.method, args);
    try t.expectEqual(Fixture.override, instance.def);
    try t.expectEqualSlices(ty.Arg, &.{ .of(.ty, .bool), .of(.ty, .i32) }, ts.items(instance.args));
    const principal = try ts.make(.{ .exists_trait = .{ .trait = Fixture.tr, .args = .no_args } });
    const dyn = try ts.make(.{ .dynamic = .{ .regions = 0, .preds = try ts.list(&.{.of(.ty, principal)}), .region = .re_erased } });
    const slots = try vtable(&s, dyn);
    defer t.allocator.free(slots);
    try t.expectEqual(6, slots.len);
    try t.expect(slots[3] == .method and slots[4] == .method);
    try t.expectEqual(Def.fromRaw(7), slots[5].super_vptr.def);
    const outer = try ts.make(.{ .adt = .{ .def = Def.fromRaw(8), .args = try ts.list(&.{.of(.ty, leaf)}) } });
    try t.expect(try needsDrop(&s, outer));
    const zero = try ts.make(.{ .ct_int = .{ .ty = .usize, .w0 = 0, .w1 = 0, .w2 = 0, .w3 = 0 } });
    try t.expect(!try needsDrop(&s, try ts.make(.{ .array = .{ .elem = outer, .len = zero } })));
    const open = try ts.make(.{ .ct_param = .{ .index = 0, .name = .empty } });
    try t.expect(!try needsDrop(&s, try ts.make(.{ .array = .{ .elem = .i32, .len = open } })));
    try t.expectError(error.UnknownArrayLength, needsDrop(&s, try ts.make(.{ .array = .{ .elem = outer, .len = open } })));
}
