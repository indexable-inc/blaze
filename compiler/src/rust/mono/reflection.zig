//! TypeId and field reflection share the same type identity as generic code.
//! Never reconstruct a field from layout: order and zero-sized fields matter.
const std = @import("std");
const types = @import("../types/mod.zig");
const T = @import("../types/ty.zig").Term;
const members = @import("../types/members.zig");
const Reflection = @import("../code/intrinsics.zig").Reflection;

pub fn identity(a: std.mem.Allocator, queue: anytype, input: T) !u128 {
    const t = try types.fold.eraseFree(queue.ts, input);
    // Two types that differ only in their impls would pass a downcast.
    if (try @import("../types/witness.zig").represent(queue.ts, t) != t) return error.GapWitnessObject;
    // It hashes names and the order of impls, which nothing records.
    if (queue.q.reads) |x| x.touch(.faulty);
    const id = try types.digest.of(a, queue.a, queue.ts, queue.q, &queue.type_names, t);
    if (queue.program != null) try queue.type_ids.put(queue.a, id, t);
    return id;
}

fn fields(queue: anytype, t: T, variant: usize) !?members.Members {
    const ts = queue.ts;
    if (ts.tag(t) == .adt) {
        const x = ts.get(t).adt;
        const adt = try queue.q.adt(x.def);
        if (variant >= adt.variants.len) return error.AssertionFailed;
        return .{ .container = t, .kind = .{ .fields = .{ .defs = adt.variants[variant].fields, .args = x.args, .variant = null } } };
    }
    if (variant != 0) return error.AssertionFailed;
    if (ts.tag(t) == .tuple) return .{ .container = t, .kind = .{ .tuple = ts.get(t).tuple.elems } };
    return null;
}

pub fn query(queue: anytype, r: Reflection) !Reflection.Answer {
    if (queue.q.reads) |reads| reads.touch(.faulty);
    const t = queue.type_ids.get(r.id) orelse return error.InvalidValue;
    const ts = queue.ts;
    switch (r.op) {
        .kind => return .{ .kind = try kindIndex(queue, t, r.dest) },
        .variants => return .{ .number = if (ts.tag(t) == .adt) (try queue.q.adt(ts.get(t).adt.def)).variants.len else 1 },
        .count, .field => {
            const list = try fields(queue, t, r.variant);
            const n = if (list) |l| l.count(ts) else 0;
            if (r.op == .count) return .{ .number = n };
            if (r.field >= n) return error.AssertionFailed;
            const key = try members.fieldKey(ts, queue.q, t, @intCast(r.variant), @intCast(r.field));
            return .{ .id = try identity(queue.scratch, queue, key) };
        },
        .actual, .name, .offset => {},
    }
    if (ts.tag(t) != .adt or ts.get(t).adt.def != queue.q.lang(.field_representing_type)) return error.InvalidValue;
    const args = ts.items(ts.get(t).adt.args);
    if (args.len != 3 or args[0].sort != .ty or ts.tag(args[1].term()) != .ct_int or ts.tag(args[2].term()) != .ct_int) return error.InvalidIntrinsic;
    const base = args[0].term();
    const variant = ts.get(args[1].term()).ct_int.w0;
    const i = ts.get(args[2].term()).ct_int.w0;
    const list = try fields(queue, base, variant) orelse return error.AssertionFailed;
    if (i >= list.count(ts)) return error.AssertionFailed;
    return switch (r.op) {
        .kind, .variants, .count, .field => unreachable,
        .offset => .{ .number = try offset(queue, base, variant, i) },
        .name => .{ .text = try queue.string(queue.q.text(try list.name(queue.q, i)), r.dest) },
        .actual => .{ .id = try identity(queue.scratch, queue, switch (list.kind) {
            .tuple => |elems| ts.items(elems)[i].term(),
            .fields => |s| try queue.normalized(try queue.q.typeOf(s.defs[i]), s.args),
            .variants => unreachable,
        }) },
    };
}

fn kindIndex(queue: anytype, t: T, kind: T) !u32 {
    const ts = queue.ts;
    const name: []const u8 = switch (ts.get(t)) {
        .prim => |p| switch (p) {
            .bool => "Bool",
            .char => "Char",
            .str => "Str",
            .never => "Other",
            .f16, .f32, .f64, .f128 => "Float",
            .i8, .i16, .i32, .i64, .i128, .isize, .u8, .u16, .u32, .u64, .u128, .usize => "Int",
        },
        .adt => |x| switch ((try queue.q.adt(x.def)).kind) {
            .enum_ => "Enum",
            .struct_ => "Struct",
            .union_ => "Union",
        },
        .tuple => "Tuple",
        .array => "Array",
        .slice => "Slice",
        .dynamic => "DynTrait",
        .ref => "Reference",
        .ptr => "Pointer",
        .fn_ptr => "FnPtr",
        .arbitrary_int => "Int",
        .fn_def, .closure, .coroutine, .coroutine_closure, .foreign, .pattern => "Other",
        .param, .alias, .via, .infer, .placeholder, .err => return error.GapOpenInstance,
        .re_infer, .re_static, .re_erased, .re_param, .re_bound, .re_placeholder, .ct_param, .ct_int, .ct_tree, .ct_str, .ct_unevaluated, .ct_infer, .list, .sig, .is_trait, .is_projection, .outlives_region, .outlives_ty, .const_has_type, .exists_trait, .exists_projection, .exists_auto => return error.NotAType,
    };
    // TypeKind is non-exhaustive. Take its variant from the library in use.
    if (ts.tag(kind) != .adt) return error.InvalidIntrinsic;
    const adt = try queue.q.adt(ts.get(kind).adt.def);
    if (adt.kind != .enum_) return error.InvalidIntrinsic;
    for (adt.variants, 0..) |v, i| {
        if (std.mem.eql(u8, queue.q.text(queue.q.name(v.def)), name)) return @intCast(i);
    }
    return error.GapTypeInfo;
}

pub fn offset(queue: anytype, t: T, variant: u32, field: u32) !usize {
    const whole = try queue.layout.get(t);
    const ts = queue.ts;
    const kind = if (ts.tag(t) == .adt) (try queue.q.adt(ts.get(t).adt.def)).kind else .struct_;
    if (kind == .union_) return 0;
    const offsets = if (kind == .enum_) (if (variant < whole.variants.len) whole.variants[variant].offsets else return error.InvalidIntrinsic) else whole.offsets;
    // A vector lists no places: its only field starts at zero.
    if (offsets.len == 0 and field == 0) return 0;
    return if (field < offsets.len) offsets[field] else error.InvalidIntrinsic;
}
