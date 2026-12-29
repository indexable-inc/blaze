//! One immutable item database and interner per cache. Storage lives in the caller's arena.
const std = @import("std");
const reads = @import("../types/reads.zig");
const IdMap = @import("../map.zig").Map;
const ty = @import("../types/ty.zig");
const Def = @import("../ids.zig").Def;
const items_api = @import("../types/query.zig");
const Adt = items_api.Adt;
const layout = @import("mod.zig");
const Layout = layout.Layout;
const Arena = @import("../../fast/arena.zig");
const shapes = layout.shapes;
const Allocator = std.mem.Allocator;
const Metadata = @FieldType(Layout, "metadata");

pub fn length(types: ty.Types, term: ty.Const) !u64 {
    if (types.tag(term) != .ct_int) return error.GapArrayLength;
    const n = types.get(term).ct_int;
    if (n.w2 != 0 or n.w3 != 0) return error.ArrayLengthOverflow;
    return @as(u64, n.w1) << 32 | n.w0;
}

/// What the fields of a coroutine are; see `flow/graph.zig`. The first is its state.
pub const Frame = struct { fields: []const ty.Ty, states: u32, conflicts: []const u8 = &.{} };
pub const Normalizer = struct {
    context: *anyopaque,
    run: *const fn (*anyopaque, ty.Term) anyerror!ty.Term,
    /// Null where nothing has the bodies that say it.
    frame: ?*const fn (*anyopaque, ty.Ty) anyerror!Frame = null,
    /// Whether the bounds of a parameter or an associated type give it a size. Null where none is left.
    sized: ?*const fn (*anyopaque, ty.Ty) anyerror!bool = null,

    /// Reads aliases and constants as `solver`, a pointer to one, does.
    pub fn of(solver: anytype) Normalizer {
        const Pointer = @TypeOf(solver);
        return .{ .context = solver, .run = struct {
            fn run(context: *anyopaque, t: ty.Term) anyerror!ty.Term {
                const s: Pointer = @ptrCast(@alignCast(context));
                var out = t;
                return if ((try s.normalize(&out)).status == .yes) out else error.GapUnnormalizedAlias;
            }
        }.run };
    }
};

fn integer(n: anytype) u128 {
    return @as(u128, n.w3) << 96 | @as(u128, n.w2) << 64 | @as(u128, n.w1) << 32 | n.w0;
}

pub fn signedInteger(ts: ty.Types, n: anytype) !i128 {
    const shift: u7 = switch (if (ty.primOf(n.ty)) |p| ty.Ty.prim(ts.fixed(p)) else n.ty) {
        ty.Ty.prim(.i8) => 120,
        ty.Ty.prim(.i16) => 112,
        ty.Ty.prim(.i32) => 96,
        ty.Ty.prim(.i64) => 64,
        ty.Ty.prim(.i128) => 0,
        else => return std.math.cast(i128, integer(n)) orelse error.GapWideDiscriminant,
    };
    return @as(i128, @bitCast(integer(n) << shift)) >> shift;
}

pub fn Cache(comptime Q: type) type {
    return struct {
        arena: Allocator,
        types: ty.Types,
        items: Q,
        answers: IdMap(ty.Ty, shapes.Id) = .empty,
        origins: struct { answers: reads.Origins(ty.Ty) = .{}, tails: reads.Origins(ty.Ty) = .{} } = .{},
        shapes: shapes.Shapes = .{},
        /// What a layout is computed from. It lasts until the outermost question has its answer.
        scratch: ?Arena = null,
        tails: IdMap(ty.Ty, ?Metadata) = .empty,
        substitutions: IdMap(Sub, ty.Term) = .empty,
        depth: u32 = 0,
        /// Evaluates the constants and aliases left in a field's type.
        normalizer: ?Normalizer = null,

        const Self = @This();
        const Sub = struct { term: ty.Term, args: ty.List };

        fn enter(self: *Self) Allocator {
            self.depth += 1;
            if (self.scratch == null) self.scratch = .init(self.arena);
            return self.scratch.?.allocator();
        }

        fn leave(self: *Self) void {
            self.depth -= 1;
            if (self.depth == 0) self.scratch.?.reset(Arena.scratch_kept);
        }

        /// The answer stays where it is as long as the cache's memory.
        pub fn get(self: *Self, t: ty.Ty) anyerror!*const Layout {
            if (self.types.tag(t) == .prim) return layout.known(self.types.get(t).prim, self.types.word());
            if (self.depth >= 256) return error.GapLayoutDepth;
            const r = reads.from(self.items);
            const entry = try self.answers.getOrPut(self.arena, t);
            if (entry.found_existing) {
                if (entry.value_ptr.* == .pending) return error.RecursiveLayout;
                self.origins.answers.met(r, t);
                return self.shapes.at(entry.value_ptr.*);
            }
            entry.value_ptr.* = .pending;
            if (r) |x| x.open();
            defer self.origins.answers.close(r, t);
            errdefer _ = self.answers.remove(t);
            const a = self.enter();
            defer self.leave();
            const id = try self.shapes.intern(self.arena, try self.compute(a, t));
            // Descending into fields may move the table.
            self.answers.getPtr(t).?.* = id;
            return self.shapes.at(id);
        }

        /// `of` with `count` fields that all start at its first byte.
        pub fn overlaid(self: *Self, of: *const Layout, count: usize) !*const Layout {
            const a = self.enter();
            defer self.leave();
            const offsets = try a.alloc(u64, count);
            @memset(offsets, 0);
            var out = of.*;
            out.offsets = offsets;
            return self.shapes.at(try self.shapes.intern(self.arena, out));
        }

        fn compute(self: *Self, scratch: Allocator, t: ty.Ty) anyerror!Layout {
            const ts = self.types;
            switch (ts.get(t)) {
                .prim => |p| return layout.primitive(p, ts.word()),
                .ref => |r| return layout.pointer(true, try self.metadata(r.ty), ts.word()),
                .ptr => |p| return layout.pointer(false, try self.metadata(p.ty), ts.word()),
                .fn_ptr => return layout.pointer(true, .none, ts.word()),
                .fn_def => return .{},
                .array => |a| return layout.array((try self.get(a.elem)).*, try length(ts, a.len)),
                .slice => |s| {
                    var out = try layout.array((try self.get(s.elem)).*, 0);
                    out.metadata = .length;
                    return out;
                },
                // The size and alignment stand in the vtable. A record adds only what precedes the object.
                .dynamic => return .{ .metadata = .vtable },
                // Nothing says how large it is. Whoever asks for a value's size must refuse by this metadata.
                .foreign => return .{ .metadata = .foreign },
                .tuple => |tuple| {
                    const elems = ts.items(tuple.elems);
                    const fields = try scratch.alloc(Layout, elems.len);
                    for (elems, fields) |elem, *field| {
                        if (elem.sort != .ty) return error.InvalidTupleField;
                        field.* = (try self.get(elem.term())).*;
                    }
                    // rustc keeps the last field of every tuple last, sized or not. Programs transmute tuples.
                    return layout.unsizable(scratch, fields, .{});
                },
                .adt => |a| return self.adtLayout(scratch, a.def, a.args),
                inline .closure, .coroutine_closure, .coroutine => |_, kind| {
                    const frame_info = if (kind == .coroutine) try self.frame(t) else null;
                    const captured = if (kind == .coroutine) frame_info.fields else try self.captures(t);
                    const fields = try scratch.alloc(Layout, captured.len);
                    for (captured, fields) |capture, *field| {
                        field.* = (try self.get(capture)).*;
                        if (field.metadata != .none) return error.UnsizedCapture;
                        if (kind == .coroutine) {
                            // Only the state always holds a value.
                            field.niche = .{};
                            field.uninhabited = false;
                        }
                    }
                    var out = if (kind == .coroutine)
                        try layout.coroutine(scratch, fields, frame_info.conflicts)
                    else
                        try layout.record(scratch, fields, .{});
                    if (kind == .coroutine) {
                        out.niche = .{
                            .offset = out.offsets[0],
                            .width = @intCast(fields[0].size),
                            .start = 0,
                            .end = frame_info.states - 1,
                        };
                    }
                    return out;
                },
                .alias => return error.GapUnnormalizedAlias,
                .arbitrary_int => |v| return @import("widths.zig").integer(v.value.bits, v.value.signed),
                .pattern => return self.pattern(t),
                .param, .placeholder, .infer => return error.GapNonMonomorphicLayout,
                .err => return error.Reported,
                .re_infer,
                .re_static,
                .re_erased,
                .re_param,
                .re_bound,
                .re_placeholder,
                .ct_param,
                .ct_int,
                .ct_tree,
                .ct_str,
                .ct_unevaluated,
                .ct_infer,
                .list,
                .sig,
                .is_trait,
                .is_projection,
                .outlives_region,
                .outlives_ty,
                .const_has_type,
                .each_field,
                .const_holds,
                .exists_trait,
                .exists_projection,
                .exists_auto,
                => return error.NotAType,
            }
        }

        fn adtLayout(self: *Self, scratch: Allocator, id: Def, args: ty.List) anyerror!Layout {
            const def = try self.items.adt(id);
            const repr = def.repr;
            if (repr.scalable) return error.GapScalableVector;
            if (def.kind != .enum_ and def.variants.len != 1) return error.InvalidVariantCount;
            if (repr.simd) {
                if (def.kind != .struct_ or def.variants[0].fields.len != 1) return error.InvalidVector;
                const field = try self.fieldType(def.variants[0].fields[0], args);
                if (self.types.tag(field) != .array) return error.InvalidVector;
                const lanes = self.types.get(field).array;
                return layout.vector(
                    (try self.get(lanes.elem)).*,
                    try length(self.types, lanes.len),
                    repr.pack != null,
                );
            }
            if (def.kind == .enum_) {
                var own = repr;
                if (own.int) |p| own.int = self.types.fixed(p);
                return layout.enumeration(scratch, try self.variantsOf(scratch, def, args), own);
            }
            const fields = try self.fieldLayouts(scratch, def.variants[0].fields, args);
            if (def.kind == .union_) return layout.unionLayout(fields, repr);
            var result = try (if (fields.len > 1 and try self.items.unsizedTail(id))
                layout.unsizable(scratch, fields, repr)
            else
                layout.record(scratch, fields, repr));
            if (def.flags.unsafe_cell) result.niche = .{};
            return result;
        }

        fn fieldLayouts(self: *Self, scratch: Allocator, ids: []const Def, args: ty.List) ![]const Layout {
            const fields = try scratch.alloc(Layout, ids.len);
            for (ids, fields) |id, *out| {
                const t = try self.fieldType(id, args);
                const l = self.get(t) catch |err| {
                    if (comptime @hasDecl(@typeInfo(Q).pointer.child, "explain")) {
                        if (err == error.Reported and self.types.flags(t).has_err) self.items.explain(id);
                    }
                    return err;
                };
                out.* = l.*;
            }
            return fields;
        }

        /// The first padding byte of a struct or union; see `layout.gap`.
        pub fn gap(self: *Self, t: ty.Ty) anyerror!?u64 {
            const a = self.types.get(t).adt;
            const def = try self.items.adt(a.def);
            if (def.kind == .enum_) return error.InvalidVariantCount;
            const scratch = self.enter();
            defer self.leave();
            const whole = try self.get(t);
            return layout.gap(
                scratch,
                whole.*,
                try self.fieldLayouts(scratch, def.variants[0].fields, a.args),
                def.kind == .union_,
            );
        }

        /// The variant of an enum that zero bytes spell; see `atZero`.
        pub fn zeroVariant(self: *Self, t: ty.Ty) anyerror!?usize {
            const a = self.types.get(t).adt;
            const def = try self.items.adt(a.def);
            if (def.kind != .enum_) return error.InvalidVariantCount;
            const scratch = self.enter();
            defer self.leave();
            return layout.variants_api.atZero((try self.get(t)).*, try self.variantsOf(scratch, def, a.args));
        }

        fn variantsOf(
            self: *Self,
            scratch: Allocator,
            def: *const Adt,
            args: ty.List,
        ) anyerror![]const layout.variants_api.Variant {
            const variants = try scratch.alloc(layout.variants_api.Variant, def.variants.len);
            for (def.variants, try self.discriminants(scratch, def), variants) |variant, value, *out| {
                out.* = .{ .fields = try self.fieldLayouts(scratch, variant.fields, args), .discriminant = value };
            }
            return variants;
        }

        /// The declared value of each variant.
        pub fn discriminants(self: *Self, a: Allocator, def: *const Adt) anyerror![]const i128 {
            const values = try a.alloc(i128, def.variants.len);
            var next: i128 = 0;
            for (def.variants, values) |variant, *out| {
                if (variant.discriminant == .explicit) {
                    const term = try self.types.make(.{ .ct_unevaluated = .{
                        .def = variant.discriminant.explicit,
                        .args = .no_args,
                    } });
                    const value = try self.normal(term);
                    if (self.types.tag(value) != .ct_int) return error.GapExplicitDiscriminant;
                    next = try signedInteger(self.types, self.types.get(value).ct_int);
                }
                out.* = next;
                next = try std.math.add(i128, next, 1);
            }
            return values;
        }

        fn pattern(self: *Self, t: ty.Ty) anyerror!Layout {
            const p = self.types.get(t).pattern;
            var out = (try self.get(p.ty)).*;
            if (p.kind == .non_null) {
                const base = self.types.get(p.ty);
                if (base != .ptr) return error.InvalidPatternBase;
                return layout.pointer(true, try self.metadata(base.ptr.ty), self.types.word());
            }
            if (self.types.tag(p.ty) != .prim or out.size == 0) return error.InvalidPatternBase;
            const range = if (p.kind == .alternatives)
                try self.widest(p.alternatives, out)
            else
                try self.interval(t, out);
            out.niche = .{ .width = @intCast(out.size), .start = range.start, .end = range.end };
            return out;
        }

        const Range = struct { start: u128, end: u128 };

        fn interval(self: *Self, t: ty.Ty, base: Layout) !Range {
            const p = self.types.get(t).pattern;
            const prim = self.types.get(p.ty).prim;
            const max = layout.mask(@intCast(base.size));
            const signed = switch (prim) {
                .i8, .i16, .i32, .i64, .i128, .isize => true,
                else => false,
            };
            const lowest: u128 = if (signed) (max >> 1) + 1 else 0;
            const highest: u128 = if (signed) max >> 1 else if (prim == .char) 0x10ffff else max;
            const start = if (p.start == ty.Term.no_args) lowest else try self.bits(p.start) & max;
            if (p.end == ty.Term.no_args) return .{ .start = start, .end = highest };
            const end = try self.bits(p.end) & max;
            return switch (p.kind) {
                .closed => .{ .start = start, .end = end },
                .half_open => .{ .start = start, .end = (end -% 1) & max },
                .non_null, .alternatives => error.InvalidPatternRange,
            };
        }

        /// Two ranges leave two gaps. The free values are the larger one.
        fn widest(self: *Self, list: ty.List, base: Layout) !Range {
            const alternatives = self.types.items(list);
            if (alternatives.len != 2) return error.GapPatternAlternatives;
            const x = try self.interval(alternatives[0].term(), base);
            const y = try self.interval(alternatives[1].term(), base);
            const max = layout.mask(@intCast(base.size));
            const xy = (y.start -% x.end -% 1) & max;
            const yx = (x.start -% y.end -% 1) & max;
            // Overlapping ranges would read as a gap of nearly every value.
            if (xy > max - yx) return error.GapPatternAlternatives;
            if (xy == yx and xy != 0) return error.GapPatternAlternatives;
            return if (xy > yx) .{ .start = y.start, .end = x.end } else .{ .start = x.start, .end = y.end };
        }

        fn bits(self: *Self, term: ty.Const) !u128 {
            const value = try self.normal(term);
            if (self.types.tag(value) != .ct_int) return error.GapPatternBound;
            return integer(self.types.get(value).ct_int);
        }

        fn normal(self: *Self, t: ty.Term) anyerror!ty.Term {
            const f = self.types.flags(t);
            if (!f.has_unevaluated and !f.has_alias) return t;
            const n = self.normalizer orelse return t;
            return n.run(n.context, t);
        }

        // Only follow the tail. Asking for the full pointee layout breaks recursive lists.
        pub fn metadata(self: *Self, t: ty.Ty) anyerror!Metadata {
            if (self.depth >= 256) return error.GapLayoutDepth;
            const r = reads.from(self.items);
            const entry = try self.tails.getOrPut(self.arena, t);
            if (entry.found_existing) {
                const known = entry.value_ptr.* orelse return error.RecursiveLayout;
                self.origins.tails.met(r, t);
                return known;
            }
            entry.value_ptr.* = null;
            if (r) |x| x.open();
            defer self.origins.tails.close(r, t);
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
                .pattern => |p| return self.metadata(p.ty),
                .alias, .param, .placeholder, .infer => {
                    if (self.normalizer) |n| if (n.sized) |sized| if (try sized(n.context, t)) return .none;
                    return error.GapUnknownMetadata;
                },
                .err => return error.Reported,
                .re_infer,
                .re_static,
                .re_erased,
                .re_param,
                .re_bound,
                .re_placeholder,
                .ct_param,
                .ct_int,
                .ct_tree,
                .ct_str,
                .ct_unevaluated,
                .ct_infer,
                .list,
                .sig,
                .is_trait,
                .is_projection,
                .outlives_region,
                .outlives_ty,
                .const_has_type,
                .each_field,
                .const_holds,
                .exists_trait,
                .exists_projection,
                .exists_auto,
                => return error.NotAType,
            }
        }

        pub fn fieldType(self: *Self, id: Def, args: ty.List) anyerror!ty.Ty {
            return self.normal(try self.substitute(try self.items.typeOf(id), args));
        }

        pub fn frame(self: *Self, t: ty.Ty) anyerror!Frame {
            const n = self.normalizer orelse return error.GapCoroutineState;
            return (n.frame orelse return error.GapCoroutineState)(n.context, t);
        }

        /// The types a closure's fields have, in the order its body names them.
        pub fn captures(self: *Self, t: ty.Ty) anyerror![]const ty.Ty {
            const args, const def = switch (self.types.get(t)) {
                inline .closure, .coroutine_closure => |c| .{ c.args, c.def },
                else => return error.ExpectedClosure,
            };
            const list = self.types.items(try self.substitute((try self.items.callable(def)).captures, args));
            const out = try self.arena.alloc(ty.Ty, list.len);
            for (list, out) |capture, *slot| {
                if (capture.sort != .ty) return error.InvalidCaptureType;
                slot.* = try @import("../types/fold.zig").forCode(self.types, try self.normal(capture.term()));
            }
            return out;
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
            return .{
                .kind = .fn_,
                .signature = .{ .regions = 0, .sig = .no_args, .constness = .not, .has_self = false },
                .captures = self.captures,
            };
        }

        fn adt(self: *const @This(), _: Def) !*const Adt {
            return &self.definition;
        }

        fn unsizedTail(_: *const @This(), _: Def) !bool {
            return false;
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
    try t.expectEqual(.foreign, (try cache.get(foreign_ty)).metadata);
    try t.expectEqual(8, (try cache.get(address)).size);
    try t.expectError(error.GapNonMonomorphicLayout, cache.get(param));
}

test {
    _ = @import("widths.zig");
}

test "rust.layout pattern types leave the values outside their ranges free" {
    const t = std.testing;
    const global = try t.allocator.create(ty.Global);
    defer t.allocator.destroy(global);
    try global.init(t.allocator);
    defer global.deinit();
    const ts: ty.Types = .{ .global = global };
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const Database = struct {
        fn unsizedTail(_: *const @This(), _: Def) !bool {
            return false;
        }

        fn callable(_: *const @This(), _: Def) !items_api.Callable {
            return error.NotCallable;
        }

        fn adt(_: *const @This(), _: Def) !*const Adt {
            return error.NotAnAdt;
        }

        fn typeOf(_: *const @This(), _: Def) !ty.Ty {
            return error.NoType;
        }
    };
    const db: Database = .{};
    var cache: Cache(*const Database) = .{ .arena = arena.allocator(), .types = ts, .items = &db };
    const make = struct {
        fn int(types: ty.Types, p: ty.Prim, v: i32) !ty.Const {
            // Literals keep the sign in every word.
            const low: u32 = @bitCast(v);
            const high: u32 = if (v < 0) 0xffffffff else 0;
            return types.make(.{ .ct_int = .{ .ty = .prim(p), .w0 = low, .w1 = high, .w2 = high, .w3 = high } });
        }

        fn range(types: ty.Types, p: ty.Prim, start: ?i32, end: ?i32, closed: bool) !ty.Ty {
            return types.make(.{ .pattern = .{
                .ty = .prim(p),
                .kind = if (closed) .closed else .half_open,
                .start = if (start) |v| try int(types, p, v) else .no_args,
                .end = if (end) |v| try int(types, p, v) else .no_args,
            } });
        }
    };
    const signed = try ts.make(.{ .pattern = .{ .ty = .i32, .kind = .alternatives, .alternatives = try ts.list(&.{
        .of(.ty, try make.range(ts, .i32, null, -1, true)),
        .of(.ty, try make.range(ts, .i32, 1, null, true)),
    }) } });
    const address = try ts.make(.{ .ptr = .{ .ty = .i32, .mutability = .not } });
    const Case = struct { t: ty.Ty, size: u64, free: u128, none: u128 };
    for ([_]Case{
        .{ .t = signed, .size = 4, .free = 1, .none = 0 },
        .{ .t = try make.range(ts, .u128, 1, null, true), .size = 16, .free = 1, .none = 0 },
        .{
            .t = try make.range(ts, .u32, 0, 1_000_000_000, false),
            .size = 4,
            .free = (1 << 32) - 1_000_000_000,
            .none = 0xffffffff,
        },
        .{ .t = try make.range(ts, .char, 1, null, true), .size = 4, .free = 0xffef0001, .none = 0 },
        .{ .t = try ts.make(.{ .pattern = .{ .ty = address, .kind = .non_null } }), .size = 8, .free = 1, .none = 0 },
    }) |c| {
        const l = try cache.get(c.t);
        try t.expectEqual(c.size, l.size);
        try t.expectEqual(layout.Class.scalar, l.class);
        try t.expectEqual(c.free, l.niche.count());
        try t.expectEqual(c.none, l.niche.reserve(1).?.value);
    }
}
