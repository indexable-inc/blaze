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
const ArrayList = std.ArrayList;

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
    if (s.q.kind(parent) != .trait or (s.q.kind(method) != .assoc_fn and s.q.kind(method) != .assoc_const)) {
        return error.NotTraitMethod;
    }
    const all = ts.items(args);
    const trait_args = try query.front(s.q, ts, parent, args);
    if (trait_args == Term.no_args or all.len != (try s.q.generics(method)).count()) return error.InstanceArity;
    const chosen = try s.selectImpl(parent, trait_args) orelse {
        // The object implements the trait itself, so only its vtable knows the body.
        if (ts.tag(all[0].term()) == .dynamic) return error.VirtualDispatch;
        if (comptime !@hasDecl(std.meta.Child(@TypeOf(s)), "traitGoal")) return error.NoImplementingItem;
        // A field operation keeps the trait method as its instance key.
        const given = switch (s.q.node(method)) {
            .item_fn => |x| x.body != .none,
            .item_const => |x| x.value != .none,
            else => false,
        };
        if (!given) {
            if (comptime !@hasDecl(@TypeOf(s.q.*), "recipe")) return error.NoImplementingItem;
            const target = ts.get(all[0].term());
            if (target != .adt or s.q.recipe(parent, target.adt.def) == null) return error.NoImplementingItem;
        }
        if ((try s.prove(try s.traitGoal(parent, trait_args))).status != .yes) return error.NoImplementingItem;
        return .{ .def = method, .args = args };
    };
    const impl = try s.q.impl(chosen.def);
    if (impl.provides(s.q, method)) |id| {
        return .{ .def = id, .args = try join(s.table.a, ts, ts.items(chosen.args), all[ts.items(trait_args).len..]) };
    }
    if (comptime @hasDecl(std.meta.Child(@TypeOf(s)), "inherited")) {
        if (try s.inherited(parent, trait_args, chosen.def, method)) |from| {
            return .{
                .def = from.def,
                .args = try join(s.table.a, ts, ts.items(from.args), all[ts.items(trait_args).len..]),
            };
        }
    }
    return .{ .def = method, .args = args };
}

/// One trait of an object: its own, or a supertrait at any depth.
pub const Shape = struct {
    /// The arguments still contain the object as Self.
    trait: Instance,
    /// Positions in `Object.methods`, in slot order: the direct supertraits' methods, then its own.
    methods: []const u32,
    /// Its direct supertraits: positions in `Object.shapes`, each before its own.
    supers: []const u32,
};
pub const Object = struct {
    /// Method arguments still contain the object as Self.
    methods: []const Instance,
    /// The principal is last. Empty when the object has only auto traits.
    shapes: []const Shape,
};

/// Every `for<'a>` shares one table, so a table is chosen with the binder's regions erased.
fn erased(s: anytype, regions: u32, t: Term) !Term {
    if (regions == 0) return t;
    const list = try s.table.a.alloc(ty.Arg, regions);
    defer s.table.a.free(list);
    @memset(list, .of(.region, .re_erased));
    return fold.open(s.ts, t, try s.ts.list(list));
}

/// The result lives in `arena`.
pub fn vtable(s: anytype, arena: A, object: Term) !Object {
    const d = switch (s.ts.get(object)) {
        .dynamic => |d| d,
        else => return error.ExpectedObject,
    };
    var b: Builder = .{ .a = arena };
    for (s.ts.items(try erased(s, d.regions, d.preds))) |pred| {
        switch (s.ts.get(pred.term())) {
            .exists_trait => |p| {
                if (b.shapes.items.len != 0) return error.MultiplePrincipalTraits;
                const args = try join(s.table.a, s.ts, &.{.of(.ty, object)}, s.ts.items(p.args));
                _ = try b.shape(s, .{ .def = p.trait, .args = args }, 0);
            },
            .exists_auto, .exists_projection => {},
            else => return error.InvalidObjectPredicate,
        }
    }
    return .{ .methods = b.methods.items, .shapes = b.shapes.items };
}

const Builder = struct {
    a: A,
    methods: ArrayList(Instance) = .empty,
    shapes: ArrayList(Shape) = .empty,
    /// Null while the trait's supertraits are being read.
    visited: IdMap(Instance, ?u32) = .empty,

    fn shape(b: *Builder, s: anytype, tr: Instance, depth: usize) anyerror!u32 {
        if (depth >= 128) return error.VtableOverflow;
        const entry = try b.visited.getOrPut(b.a, tr);
        if (entry.found_existing) return entry.value_ptr.* orelse error.SupertraitCycle;
        entry.value_ptr.* = null;
        var methods: ArrayList(u32) = .empty;
        var supers: ArrayList(u32) = .empty;
        for (try s.q.superPredicates(tr.def)) |pred| {
            const p = switch (s.ts.get(try fold.subst(s.ts, pred, tr.args))) {
                .is_trait => |p| p,
                .outlives_ty, .outlives_region, .is_projection => continue,
                else => return error.InvalidSuperPredicate,
            };
            if (p.polarity != .positive) return error.UnsupportedSupertrait;
            if (p.trait == s.q.lang(.meta_sized) or p.trait == s.q.lang(.pointee_sized)) continue;
            if (p.trait == s.q.lang(.sized)) return error.NonDispatchableTrait;
            const super = try b.shape(s, .{ .def = p.trait, .args = try erased(s, p.regions, p.args) }, depth + 1);
            try supers.append(b.a, super);
            for (b.shapes.items[super].methods) |m| {
                if (std.mem.indexOfScalar(u32, methods.items, m) == null) try methods.append(b.a, m);
            }
        }
        for ((try s.q.trait(tr.def)).items) |item| {
            if (s.q.kind(item) != .assoc_fn or try sizedOnly(s, item)) continue;
            const sig = try s.q.signature(item);
            if (!sig.has_self or sig.suspends()) return error.NonDispatchableMethod;
            var args = tr.args;
            // A lifetime that a where clause names is a parameter, and one table serves every lifetime.
            for ((try s.q.generics(item)).own) |param| {
                if (param.sort != .region) return error.GenericObjectMethod;
                args = try join(s.table.a, s.ts, s.ts.items(args), &.{.of(.region, .re_erased)});
            }
            if (try uncallable(s, item, args)) continue;
            try methods.append(b.a, @intCast(b.methods.items.len));
            try b.methods.append(b.a, .{ .def = item, .args = args });
        }
        const id: u32 = @intCast(b.shapes.items.len);
        try b.shapes.append(b.a, .{ .trait = tr, .methods = methods.items, .supers = supers.items });
        b.visited.getPtr(tr).?.* = id;
        return id;
    }

    /// A call through the object needs the method's own clauses to hold for the object. Where they do not, no
    /// slot can be used, and an impl's method need not exist for a type that lacks them either:
    /// `Iterator::__iterator_get_unchecked` asks for `Self: TrustedRandomAccessNoCoerce`.
    fn uncallable(s: anytype, item: Def, args: Term) anyerror!bool {
        if (comptime !@hasDecl(std.meta.Child(@TypeOf(s)), "traitGoal")) return false;
        for (try s.q.predicates(item)) |pred| {
            var goal = s.ts.get(try s.asCompared(try fold.subst(s.ts, pred, args)));
            if (goal != .is_trait) continue;
            // Only a const caller owes a conditional bound, and no call through a table is const: `Iterator::nth`
            // asks for `Item: [const] Destruct`, which a box does not have.
            if (goal.is_trait.constness == .maybe) goal.is_trait.constness = .not;
            if ((try s.prove(try s.ts.make(goal))).status == .no) return true;
        }
        return false;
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
    return needsDropWith(s, t, EachOwes{});
}

/// Each coroutine needs a drop, as its glue decides by the state that it is in.
pub const EachOwes = struct {
    pub fn owes(_: EachOwes, _: Term) !bool {
        return true;
    }
};

/// `coroutines.owes(t)` says whether a value of the coroutine `t` needs it.
pub fn needsDropWith(s: anytype, t: Term, coroutines: anytype) !bool {
    var seen: IdMap(Term, bool) = .empty;
    defer seen.deinit(s.table.a);
    return dropInner(s, t, coroutines, &seen, 0);
}

fn dropInner(s: anytype, t: Term, coroutines: anytype, seen: *IdMap(Term, bool), depth: usize) anyerror!bool {
    if (depth >= 128) return error.DropOverflow;
    const ts = s.ts;
    switch (ts.get(t)) {
        .prim, .arbitrary_int, .fn_def, .fn_ptr, .ptr, .ref, .foreign => return false,
        .dynamic => return true,
        .array => |arr| {
            // Elements without a destructor settle an array of any length.
            const known = ts.get(arr.len);
            if (known == .ct_int and known.ct_int.w0 | known.ct_int.w1 | known.ct_int.w2 | known.ct_int.w3 == 0) {
                return false;
            }
            // One of unknown length may have elements.
            return dropInner(s, arr.elem, coroutines, seen, depth + 1);
        },
        .slice => |slice| return dropInner(s, slice.elem, coroutines, seen, depth + 1),
        .pattern => |p| return dropInner(s, p.ty, coroutines, seen, depth + 1),
        .coroutine => return coroutines.owes(t),
        .tuple, .closure, .coroutine_closure, .adt => {},
        .alias => {
            if (comptime !@hasDecl(@TypeOf(s.*), "normalize")) return error.UnnormalizedDropType;
            var concrete = t;
            if ((try s.normalize(&concrete)).status != .yes) return error.UnnormalizedDropType;
            if (concrete == t) return if (ts.field(t, .alias, .kind) == .opaque_) true else error.UnnormalizedDropType;
            return dropInner(s, concrete, coroutines, seen, depth + 1);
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
            if (info.kind != .union_) {
                for (info.variants) |variant| {
                    for (variant.fields) |field| {
                        const ft = try fold.subst(ts, try s.q.typeOf(field), adt.args);
                        if (try dropInner(s, ft, coroutines, seen, depth + 1)) return true;
                    }
                }
            }
        },
        .tuple => |tuple| {
            for (ts.items(tuple.elems)) |elem| {
                if (try dropInner(s, elem.term(), coroutines, seen, depth + 1)) return true;
            }
        },
        inline .closure, .coroutine_closure => |c| {
            for (ts.items(try fold.subst(ts, (try s.q.callable(c.def)).captures, c.args))) |field| {
                if (try dropInner(s, field.term(), coroutines, seen, depth + 1)) return true;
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
        if (id == destructor and s.ts.field(s.ts.items(args)[0].term(), .adt, .def) != droppable) return null;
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

        pub fn generics(_: Q, id: Def) !*const query.Generics {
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
            return &.{
                .kind = .struct_,
                .repr = .{},
                .variants = &.{.{
                    .def = .none,
                    .constructor = null,
                    .shape = .tuple,
                    .fields = &.{.none},
                    .discriminant = .previous_plus_one,
                }},
            };
        }

        pub fn typeOf(q: Q, _: Def) !Term {
            return q.ty_of;
        }

        fn callable(_: Q, _: Def) !query.Callable {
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
    for (&supers, 6..) |*p, i| p.* = try ts.traitGoal(Def.fromRaw(@intCast(i)), self);
    const prefix = try ts.list(&.{.of(.ty, .bool)});
    var s: Fixture = .{
        .ts = ts,
        .table = .{ .a = t.allocator },
        .q = .{ .supers = &supers, .ty_of = param },
        .chosen = .{ .def = .none, .args = prefix },
    };
    const leaf = try ts.make(.{ .adt = .{ .def = Fixture.droppable, .args = prefix } });
    const args = try ts.list(&.{ .of(.ty, leaf), .of(.ty, .i32) });
    const instance = try resolveInstance(&s, Fixture.method, args);
    try t.expectEqual(Fixture.override, instance.def);
    try t.expectEqualSlices(ty.Arg, &.{ .of(.ty, .bool), .of(.ty, .i32) }, ts.items(instance.args));
    const principal = try ts.make(.{ .exists_trait = .{ .trait = Fixture.tr, .args = .no_args } });
    const dyn = try ts.make(.{ .dynamic = .{
        .regions = 0,
        .preds = try ts.list(&.{.of(.ty, principal)}),
        .region = .re_erased,
    } });
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const object = try vtable(&s, arena.allocator(), dyn);
    try t.expectEqual(2, object.methods.len);
    try t.expectEqual(3, object.shapes.len);
    try t.expectEqualSlices(u32, &.{ 0, 1 }, object.shapes[2].methods);
    try t.expectEqualSlices(u32, &.{ 0, 1 }, object.shapes[2].supers);
    try t.expectEqualSlices(u32, &.{1}, object.shapes[1].methods);
    try t.expectEqual(Def.fromRaw(7), object.shapes[1].trait.def);
    const outer = try ts.make(.{ .adt = .{ .def = Def.fromRaw(8), .args = try ts.list(&.{.of(.ty, leaf)}) } });
    try t.expect(try needsDrop(&s, outer));
    const zero = try ts.make(.{ .ct_int = .{ .ty = .usize, .w0 = 0, .w1 = 0, .w2 = 0, .w3 = 0 } });
    try t.expect(!try needsDrop(&s, try ts.make(.{ .array = .{ .elem = outer, .len = zero } })));
    const open = try ts.make(.{ .ct_param = .{ .index = 0, .name = .empty } });
    try t.expect(!try needsDrop(&s, try ts.make(.{ .array = .{ .elem = .i32, .len = open } })));
    try t.expect(try needsDrop(&s, try ts.make(.{ .array = .{ .elem = outer, .len = open } })));
}
