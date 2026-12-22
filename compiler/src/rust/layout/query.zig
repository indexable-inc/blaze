//! One immutable item database and interner per cache. Storage lives in the caller's arena.
const std = @import("std");
const ty = @import("../types/ty.zig");
const Def = @import("../ids.zig").Def;
const items_api = @import("../items/query.zig");
const Adt = items_api.Adt;
const layout = @import("mod.zig");
const Layout = layout.Layout;
const Metadata = @FieldType(Layout, "metadata");

pub fn length(types: ty.Types, term: ty.Const) !u64 {
    if (types.tag(term) != .ct_int) return error.GapArrayLength;
    const n = types.get(term).ct_int;
    if (n.w2 != 0 or n.w3 != 0) return error.ArrayLengthOverflow;
    return @as(u64, n.w1) << 32 | n.w0;
}

pub fn Cache(comptime Q: type) type {
    return struct {
        arena: std.mem.Allocator,
        types: ty.Types,
        items: Q,
        answers: std.AutoHashMapUnmanaged(ty.Ty, ?Layout) = .empty,
        tails: std.AutoHashMapUnmanaged(ty.Ty, ?Metadata) = .empty,
        substitutions: std.AutoHashMapUnmanaged(Sub, ty.Term) = .empty,
        depth: u32 = 0,

        const Self = @This();
        const Sub = struct { term: ty.Term, args: ty.List };

        pub fn get(self: *Self, t: ty.Ty) anyerror!Layout {
            if (self.types.tag(t) == .prim) return layout.primitive(self.types.get(t).prim);
            if (self.depth >= 256) return error.GapLayoutDepth;
            const entry = try self.answers.getOrPut(self.arena, t);
            if (entry.found_existing) return entry.value_ptr.* orelse error.RecursiveLayout;
            entry.value_ptr.* = null;
            errdefer _ = self.answers.remove(t);
            self.depth += 1;
            defer self.depth -= 1;
            const result = try self.compute(t);
            // Descending into fields may move the table.
            self.answers.getPtr(t).?.* = result;
            return result;
        }

        fn compute(self: *Self, t: ty.Ty) anyerror!Layout {
            const ts = self.types;
            switch (ts.get(t)) {
                .prim => |p| return layout.primitive(p),
                .ref => |r| return layout.pointer(true, try self.metadata(r.ty)),
                .ptr => |p| return layout.pointer(false, try self.metadata(p.ty)),
                .fn_ptr => return layout.pointer(true, .none),
                .fn_def => return self.get(.unit),
                .array => |a| return layout.array(try self.get(a.elem), try length(ts, a.len)),
                .slice => |s| {
                    var out = try layout.array(try self.get(s.elem), 0);
                    out.metadata = .length;
                    return out;
                },
                .dynamic => return error.GapDynamicSize,
                .foreign => return error.GapForeignSize,
                .tuple => |tuple| {
                    const elems = ts.items(tuple.elems);
                    const fields = try self.arena.alloc(Layout, elems.len);
                    for (elems, fields) |elem, *field| {
                        if (elem.sort != .ty) return error.InvalidTupleField;
                        field.* = try self.get(elem.term());
                    }
                    return layout.record(self.arena, fields, .{});
                },
                .adt => |a| return self.adtLayout(try self.items.adt(a.def), a.args),
                inline .closure, .coroutine_closure => |closure| {
                    const callable = try self.items.callable(closure.def);
                    const captures = ts.items(try self.substitute(callable.captures, closure.args));
                    const fields = try self.arena.alloc(Layout, captures.len);
                    for (captures, fields) |capture, *field| {
                        if (capture.sort != .ty) return error.InvalidCaptureType;
                        field.* = try self.get(capture.term());
                        if (field.metadata != .none) return error.UnsizedCapture;
                    }
                    return layout.record(self.arena, fields, .{});
                },
                .coroutine => return error.GapCoroutineState,
                .alias => return error.GapUnnormalizedAlias,
                .arbitrary_int => |v| return @import("../ext/types/widths.zig").integer(v.value.bits, v.value.signed),
                .pattern => return error.GapPatternNiche,
                .via => |v| return self.get(v.ty),
                .param, .placeholder, .infer => return error.GapNonMonomorphicLayout,
                .err => return error.Reported,
                .re_infer, .re_static, .re_erased, .re_param, .re_bound, .re_placeholder, .ct_param, .ct_int, .ct_tree, .ct_str, .ct_unevaluated, .ct_infer, .list, .sig, .is_trait, .is_projection, .outlives_region, .outlives_ty, .const_has_type, .exists_trait, .exists_projection, .exists_auto => return error.NotAType,
            }
        }

        fn adtLayout(self: *Self, def: *const Adt, args: ty.List) anyerror!Layout {
            const repr = def.repr;
            if (repr.scalable) return error.GapScalableVector;
            if (def.kind != .enum_ and def.variants.len != 1) return error.InvalidVariantCount;
            if (repr.simd) {
                if (def.kind != .struct_ or def.variants[0].fields.len != 1) return error.InvalidVector;
                const field = try self.fieldType(def.variants[0].fields[0], args);
                if (self.types.tag(field) != .array) return error.InvalidVector;
                const lanes = self.types.get(field).array;
                return layout.vector(try self.get(lanes.elem), try length(self.types, lanes.len));
            }
            const variants = try self.arena.alloc(Layout, if (def.kind == .enum_) def.variants.len else 0);
            for (def.variants, 0..) |variant, i| {
                if (variant.discriminant == .explicit) return error.GapExplicitDiscriminant;
                const fields = try self.arena.alloc(Layout, variant.fields.len);
                for (variant.fields, fields) |id, *out| out.* = try self.get(try self.fieldType(id, args));
                switch (def.kind) {
                    .struct_ => {
                        var result = try layout.record(self.arena, fields, repr);
                        if (def.flags.unsafe_cell) result.niche = .{};
                        return result;
                    },
                    .union_ => return layout.unionLayout(fields, repr),
                    .enum_ => variants[i] = try layout.record(self.arena, fields, .{ .c = repr.c or repr.int != null }),
                }
            }
            return layout.enumeration(self.arena, variants, repr);
        }

        // Only follow the tail. Asking for the full pointee layout breaks recursive lists.
        fn metadata(self: *Self, t: ty.Ty) anyerror!Metadata {
            if (self.depth >= 256) return error.GapLayoutDepth;
            const entry = try self.tails.getOrPut(self.arena, t);
            if (entry.found_existing) return entry.value_ptr.* orelse error.RecursiveLayout;
            entry.value_ptr.* = null;
            errdefer _ = self.tails.remove(t);
            self.depth += 1;
            defer self.depth -= 1;
            const result = try self.tail(t);
            self.tails.getPtr(t).?.* = result;
            return result;
        }

        fn tail(self: *Self, t: ty.Ty) anyerror!Metadata {
            switch (self.types.get(t)) {
                .prim => |p| return if (p == .str) .length else .none,
                .slice => return .length,
                .foreign => return .foreign,
                .dynamic => return .vtable,
                .tuple => |tuple| {
                    const elems = self.types.items(tuple.elems);
                    if (elems.len == 0) return .none;
                    return self.metadata(elems[elems.len - 1].term());
                },
                .adt => |a| {
                    const def = try self.items.adt(a.def);
                    if (def.kind != .struct_) return .none;
                    if (def.variants.len != 1) return error.InvalidVariantCount;
                    const fields = def.variants[0].fields;
                    if (fields.len == 0) return .none;
                    return self.metadata(try self.fieldType(fields[fields.len - 1], a.args));
                },
                .ptr, .ref, .array, .fn_ptr, .fn_def, .closure, .coroutine, .coroutine_closure => return .none,
                .arbitrary_int => return .none,
                inline .pattern, .via => |p| return self.metadata(p.ty),
                .alias, .param, .placeholder, .infer => return error.GapUnknownMetadata,
                .err => return error.Reported,
                .re_infer, .re_static, .re_erased, .re_param, .re_bound, .re_placeholder, .ct_param, .ct_int, .ct_tree, .ct_str, .ct_unevaluated, .ct_infer, .list, .sig, .is_trait, .is_projection, .outlives_region, .outlives_ty, .const_has_type, .exists_trait, .exists_projection, .exists_auto => return error.NotAType,
            }
        }

        pub fn fieldType(self: *Self, id: Def, args: ty.List) anyerror!ty.Ty {
            return self.substitute(try self.items.typeOf(id), args);
        }

        fn substitute(self: *Self, t: ty.Term, args: ty.List) anyerror!ty.Term {
            if (!self.types.flags(t).has_param) return t;
            if (self.depth >= 256) return error.GapLayoutDepth;
            self.depth += 1;
            defer self.depth -= 1;
            const key: Sub = .{ .term = t, .args = args };
            if (self.substitutions.get(key)) |hit| return hit;
            const result = try @import("../types/fold.zig").subst(self.types, t, args);
            try self.substitutions.put(self.arena, key, result);
            return result;
        }
    };
}

test "rust.layout generic substitution, recursive pointers and rejected cycles" {
    const t = std.testing;
    const global = try t.allocator.create(ty.Global);
    defer t.allocator.destroy(global);
    try global.init(t.allocator);
    defer global.deinit();
    const ts: ty.Types = .{ .global = global };
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();

    const Database = struct {
        definition: Adt,
        fields: [2]ty.Ty,
        captures: ty.List = .no_args,
        fn callable(self: *const @This(), _: Def) !items_api.Callable {
            return .{ .kind = .fn_, .signature = .{ .regions = 0, .sig = .no_args, .constness = .not, .has_self = false }, .captures = self.captures };
        }
        fn adt(self: *const @This(), _: Def) !*const Adt {
            return &self.definition;
        }
        fn typeOf(self: *const @This(), id: Def) !ty.Ty {
            return self.fields[id.index];
        }
    };
    const id = Def.fromRaw(2);
    const fields = [_]Def{ Def.fromRaw(0), Def.fromRaw(1) };
    const variants = [_]Adt.Variant{.{
        .def = id,
        .constructor = null,
        .shape = .record,
        .fields = &fields,
        .discriminant = .previous_plus_one,
    }};
    const param = try ts.make(.{ .param = .{ .index = 0, .name = .empty } });
    const node = try ts.make(.{ .adt = .{ .def = id, .args = try ts.list(&.{.of(.ty, param)}) } });
    const link = try ts.make(.{ .ptr = .{ .ty = node, .mutability = .not } });
    const db: Database = .{
        .definition = .{ .kind = .struct_, .repr = .{}, .variants = &variants },
        .fields = .{ param, link },
    };
    const Table = Cache(*const Database);
    var cache: Table = .{ .arena = arena.allocator(), .types = ts, .items = &db };
    for ([_]ty.Prim{ .u8, .u128 }, [_]u64{ 16, 32 }) |p, size| {
        const instance = try ts.make(.{ .adt = .{ .def = id, .args = try ts.list(&.{.of(.ty, .prim(p))}) } });
        try t.expectEqual(size, (try cache.get(instance)).size);
        try t.expectEqual(size, (try cache.get(instance)).size);
    }
    var closure_db = db;
    closure_db.captures = try ts.list(&.{ .of(.ty, param), .of(.ty, .prim(.u64)) });
    var closures: Table = .{ .arena = arena.allocator(), .types = ts, .items = &closure_db };
    const captured = try ts.make(.{ .closure = .{ .def = id, .args = try ts.list(&.{.of(.ty, .prim(.u16))}) } });
    const closure_info = try closures.get(captured);
    try t.expectEqual(layout.Class.pair, closure_info.class);
    try t.expectEqualSlices(u64, &.{ 8, 0 }, closure_info.offsets);
    const invalid: Database = .{ .definition = db.definition, .fields = .{ param, node } };
    var cyclic: Table = .{ .arena = arena.allocator(), .types = ts, .items = &invalid };
    const instance = try ts.make(.{ .adt = .{ .def = id, .args = try ts.list(&.{.of(.ty, .i32)}) } });
    try t.expectError(error.RecursiveLayout, cyclic.get(instance));
    try t.expectEqual(0, cyclic.answers.count());
    const slice = try ts.make(.{ .slice = .{ .elem = .i32 } });
    const wide = try ts.make(.{ .ref = .{ .ty = slice, .region = .re_erased, .mutability = .not } });
    try t.expectEqual(16, (try cache.get(wide)).size);

    const tail_db: Database = .{ .definition = db.definition, .fields = .{ param, slice } };
    var tails: Table = .{ .arena = arena.allocator(), .types = ts, .items = &tail_db };
    const ptr = try ts.make(.{ .ptr = .{ .ty = instance, .mutability = .not } });
    try t.expectEqual(16, (try tails.get(ptr)).size);
    try t.expectEqual(8, (try cache.get(ptr)).size);

    const count = try ts.make(.{ .ct_param = .{ .index = 1, .name = .empty } });
    const arr = try ts.make(.{ .array = .{ .elem = param, .len = count } });
    const arr_db: Database = .{ .definition = db.definition, .fields = .{ param, arr } };
    var arrays: Table = .{ .arena = arena.allocator(), .types = ts, .items = &arr_db };
    try t.expectError(error.MissingArgument, arrays.get(instance));
    for ([_]u32{ 0, 1, 1024 }) |n| {
        const len = try ts.make(.{ .ct_int = .{
            .ty = .usize,
            .w0 = n,
            .w1 = 0,
            .w2 = 0,
            .w3 = 0,
        } });
        const args = try ts.list(&.{ .of(.ty, .i32), .of(.const_, len) });
        const concrete = try ts.make(.{ .adt = .{ .def = id, .args = args } });
        try t.expectEqual(4 * (n + 1), (try arrays.get(concrete)).size);
    }
    const too_long = try ts.make(.{ .ct_int = .{
        .ty = .usize,
        .w0 = 0,
        .w1 = 0,
        .w2 = 1,
        .w3 = 0,
    } });
    const huge = try ts.make(.{ .array = .{ .elem = .i32, .len = too_long } });
    try t.expectError(error.ArrayLengthOverflow, arrays.get(huge));

    const explicit = [_]Adt.Variant{.{
        .def = id,
        .constructor = null,
        .shape = .unit,
        .fields = &.{},
        .discriminant = .{ .explicit = Def.fromRaw(3) },
    }};
    const tagged: Database = .{
        .definition = .{ .kind = .enum_, .variants = &explicit, .repr = .{} },
        .fields = .{ param, link },
    };
    var enums: Table = .{ .arena = arena.allocator(), .types = ts, .items = &tagged };
    try t.expectError(error.GapExplicitDiscriminant, enums.get(instance));
    try t.expectEqual(0, enums.answers.count());

    const foreign_ty = try ts.make(.{ .foreign = .{ .def = id } });
    const address = try ts.make(.{ .ptr = .{ .ty = foreign_ty, .mutability = .mut } });
    try t.expectError(error.GapForeignSize, cache.get(foreign_ty));
    try t.expectEqual(8, (try cache.get(address)).size);
    try t.expectError(error.GapNonMonomorphicLayout, cache.get(param));
}

test {
    _ = @import("../ext/types/widths.zig");
}
