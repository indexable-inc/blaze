const g = @import("../flow/graph.zig");
const ty = @import("../types/ty.zig");
const T = ty.Ty;

pub fn emit(b: anytype, queue: anytype, key: T) !void {
    const ts = queue.ts;
    const method = ts.get(key).fn_def;
    const args = ts.items(method.args);
    if (args.len != 2 or args[1].sort != .ty) return error.InvalidTraitArguments;
    const t = args[0].term();
    const a = ts.get(t).adt;
    const adt = try queue.q.adt(a.def);
    _ = try b.local(T.unit);
    const self = try b.local(try ts.make(.{ .ref = .{ .ty = t, .mutability = .not, .region = .re_erased } }));
    const state = try b.local(try ts.make(.{ .ref = .{
        .ty = args[1].term(),
        .mutability = .mut,
        .region = .re_erased,
    } }));

    // Match derive's input stream. Single-variant enums have no tag in it.
    if (adt.kind == .enum_ and adt.variants.len > 1) {
        const tag: T = .prim(adt.repr.int orelse .isize);
        const value = try b.local(tag);
        const place = try b.project(self, .deref);
        try b.statements.append(b.a, .{ .assign = .{ .place = .of(value), .value = .{ .discriminant = place } } });
        const ref = try b.local(try ts.make(.{ .ref = .{ .ty = tag, .mutability = .not, .region = .re_erased } }));
        try b.statements.append(b.a, .{ .assign = .{
            .place = .of(ref),
            .value = .{ .ref = .{ .region = .erased, .kind = .shared, .place = .of(value) } },
        } });
        try feed(b, ts, key, tag, ref, state);
    }

    for (adt.variants) |variant| {
        if (variant.fields.len != 0) break;
    } else {
        try b.end(.return_);
        return b.finish(queue, key, 2);
    }
    const start = if (adt.kind == .enum_) try b.dispatch(self, adt) else null;
    for (adt.variants, 0..) |variant, v| {
        if (start) |first| b.targets.items[first + v].block = @fromBackingInt(@intCast(b.blocks.items.len));
        for (variant.fields, 0..) |id, i| {
            const field = try queue.normalized(try queue.q.typeOf(id), a.args);
            const ref = try b.borrow(self, if (start != null) @intCast(v) else null, @intCast(i), field, ts);
            try feed(b, ts, key, field, ref, state);
        }
        try b.end(.return_);
    }
    try b.finish(queue, key, 2);
}

fn feed(b: anytype, ts: ty.Types, key: T, t: T, ref: g.Local, state: g.Local) !void {
    const method = ts.get(key).fn_def;
    const args = try ts.list(&.{ .of(.ty, t), ts.items(method.args)[1] });
    const item = try ts.make(.{ .fn_def = .{ .def = method.def, .args = args } });
    const start: u32 = @intCast(b.operands.items.len);
    try b.operands.appendSlice(b.a, &.{ .{ .copy = .of(ref) }, .{ .copy = .of(state) } });
    try b.end(.{ .call = .{
        .callee = .{ .constant = .{ .ty = item, .value = .zero_sized } },
        .args = .{ .start = start, .len = 2 },
        .dest = .of(.ret),
        .target = @fromBackingInt(@intCast(b.blocks.items.len + 1)),
        .unwind = b.unwind,
    } });
}
