//! Proves an impl of the `plain_data` or `zeroable` language trait. The impl
//! is the author's promise that raw bytes break no rule of the type; what the
//! layout says is checked here, once, where the impl is written. Every field
//! has to implement the trait too, so a promise is never bypassed from outside.
const std = @import("std");
const query = @import("../../items/query.zig");
const types = @import("../../types/mod.zig");
const ty = @import("../../types/ty.zig");
const layout = @import("../../layout/mod.zig");
const Def = @import("../../ids.zig").Def;
const propagate = @import("../../items/coherence.zig").propagate;

/// Each reason is reported at the definition it speaks about.
pub const Reason = enum {
    /// The compiler answers for every type that is not a struct, enum or union.
    raw_bytes_need_a_struct,
    field_is_not_plain_data,
    field_is_not_zeroable,
    /// Padding follows this field, or this field of a union is too short.
    padding_after_field,
    padding_in_type,
    /// Some byte patterns are not a value of the enum.
    enum_is_not_plain_data,
    /// Bytes read through a shared reference could change.
    interior_mutability,
    no_variant_at_zero,
    /// Whether there is padding or a zero variant depends on a type parameter.
    layout_depends_on_parameter,
};

pub fn check(q: anytype, d: Def, i: *const query.Impl, plain: bool) query.Error!void {
    const found = prove(q, d, i, plain) catch |err| return propagate(q, d, err);
    if (found) |f| return q.fail(f.at, @tagName(f.reason));
}

const Found = struct { at: Def, reason: Reason };

fn prove(q: anytype, d: Def, i: *const query.Impl, plain: bool) anyerror!?Found {
    if (q.types.tag(i.self) != .adt) return .{ .at = d, .reason = .raw_bytes_need_a_struct };
    const self = q.types.get(i.self).adt;
    const def = try q.adt(self.def);
    if (plain and def.kind == .enum_) return .{ .at = d, .reason = .enum_is_not_plain_data };
    if (plain and def.flags.unsafe_cell) return .{ .at = d, .reason = .interior_mutability };

    const Q = @TypeOf(q);
    const Solver = types.solve.Solver(Q);
    var arena = std.heap.ArenaAllocator.init(q.query_scratch orelse q.types.allocator());
    defer arena.deinit();
    const a = arena.allocator();
    var local: ty.Types.Local = undefined;
    try local.init(a);
    const ts: ty.Types = .{ .global = q.types.global, .local = &local };
    var table: types.infer.Table = .init(a, ts);
    defer table.deinit();
    var memo: types.solve.Cache = .{};
    const facts = try q.predicates(d);
    const env = try a.alloc(ty.Arg, facts.len);
    for (env, facts) |*arg, fact| arg.* = .of(.ty, fact);
    var solver = Solver.init(q, &table, &memo, try ts.list(env));
    const Normal = struct {
        fn run(context: *anyopaque, t: ty.Term) anyerror!ty.Term {
            const s: *Solver = @ptrCast(@alignCast(context));
            var out = t;
            return if ((try s.normalize(&out)).status == .yes) out else error.GapUnnormalizedAlias;
        }
    };
    var cache: layout.Cache(Q) = .{ .arena = a, .types = ts, .items = q, .normalizer = .{ .context = &solver, .run = Normal.run } };

    // Lifetimes do not change a layout.
    const bare = try types.fold.erase(ts, i.self);
    const open = ts.flags(bare).has_param;
    var variant: usize = 0;
    if (def.kind == .enum_) {
        if (open) return .{ .at = d, .reason = .layout_depends_on_parameter };
        variant = try cache.zeroVariant(bare) orelse return .{ .at = d, .reason = .no_variant_at_zero };
    } else if (def.variants.len != 1) return error.InvalidVariantCount;
    const fields = def.variants[variant].fields;
    for (fields) |field| {
        const answer = try solver.require(i.trait.?.def, try cache.fieldType(field, self.args));
        switch (answer.status) {
            .yes => {},
            .no => return .{ .at = field, .reason = if (plain) .field_is_not_plain_data else .field_is_not_zeroable },
            .ambiguous, .overflow => return error.GapFieldBytes,
        }
    }
    if (!plain) return null;
    if (open) return if (def.repr.alignment == null and try uniform(q, &cache, fields, self.args)) null else .{ .at = d, .reason = .layout_depends_on_parameter };
    const at = try cache.gap(bare) orelse return null;
    if (def.kind == .union_) {
        for (fields) |field| if ((try cache.get(try cache.fieldType(field, self.args))).size == at) return .{ .at = field, .reason = .padding_after_field };
    } else {
        const whole = try cache.get(bare);
        for (fields, whole.offsets) |field, start| {
            const size = (try cache.get(try cache.fieldType(field, self.args))).size;
            if (size != 0 and start + size == at) return .{ .at = field, .reason = .padding_after_field };
        }
    }
    return .{ .at = d, .reason = .padding_in_type };
}

/// Fields that are all one type, or arrays of it, leave no padding whatever
/// the type is: its size is a multiple of its alignment. In a union the sizes
/// have to match as well, so arrays do not count there.
fn uniform(q: anytype, cache: anytype, fields: []const Def, args: ty.List) !bool {
    const ts = q.types;
    var one: ?ty.Term = null;
    for (fields) |field| {
        var t = try cache.fieldType(field, args);
        if (ts.tag(t) == .adt and (try q.adt(ts.get(t).adt.def)).flags.phantom_data) continue;
        if ((try q.adt(q.parent(field).?)).kind == .struct_) while (ts.tag(t) == .array) {
            t = ts.get(t).array.elem;
        };
        if (one) |known| if (known != t) return false;
        one = t;
    }
    return true;
}
