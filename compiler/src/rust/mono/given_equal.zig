const g = @import("../flow/graph.zig");
const ty = @import("../types/ty.zig");
const numbers = @import("../types/numbers.zig");

/// A failed comparison already left false in the return place.
fn requireEqual(b: anytype, out: g.Place) !void {
    const next: u32 = @intCast(b.blocks.items.len + 1);
    const start: u32 = @intCast(b.targets.items.len);
    try b.targets.append(b.a, .{ .value = 0, .block = @fromBackingInt(next) });
    try b.end(.{ .switch_int = .{
        .value = .{ .copy = out },
        .ty = .bool,
        .targets = .{ .start = start, .len = 1 },
        .otherwise = @fromBackingInt(next + 1),
    } });
    try b.end(.return_);
}

fn tag(b: anytype, value: g.Local, t: ty.Ty) !g.Operand {
    const place = g.Place.of(try b.local(t));
    const source = try b.project(value, .deref);
    try b.statements.append(b.a, .{ .assign = .{ .place = place, .value = .{ .discriminant = source } } });
    return .{ .copy = place };
}

pub fn emit(b: anytype, queue: anytype, key: ty.Ty) !void {
    const ts = queue.ts;
    const f = ts.get(key).fn_def;
    const t = ts.items(f.args)[0].term();
    const a = ts.get(t).adt;
    const adt = try queue.q.adt(a.def);
    const out = g.Place.of(try b.local(.bool));
    const ref = try ts.make(.{ .ref = .{ .ty = t, .mutability = .not, .region = .re_erased } });
    const left = try b.local(ref);
    const right = try b.local(ref);
    if (adt.variants.len == 0) {
        try b.end(.unreachable_);
        return b.finish(queue, key, 2);
    }

    // Both downcasts must be valid before either field can be borrowed.
    const targets = if (adt.kind == .enum_) blk: {
        const repr = ty.Ty.prim(adt.repr.int orelse .isize);
        const lhs = try tag(b, left, repr);
        const rhs = try tag(b, right, repr);
        try b.statements.append(b.a, .{ .assign = .{
            .place = out,
            .value = .{ .binary = .{ .op = .eq, .lhs = lhs, .rhs = rhs } },
        } });
        try requireEqual(b, out);
        break :blk try b.dispatch(left, adt);
    } else null;

    for (adt.variants, 0..) |variant, v| {
        if (targets) |start| b.targets.items[start + v].block = @fromBackingInt(@intCast(b.blocks.items.len));
        const arm: ?u32 = if (targets != null) @intCast(v) else null;
        if (variant.fields.len == 0) {
            const yes = try numbers.integerTerm(ts, .bool, 1);
            try b.statements.append(b.a, .{ .assign = .{
                .place = out,
                .value = .{ .use = .{ .constant = .{ .ty = .bool, .value = .{ .term = yes } } } },
            } });
        }
        for (variant.fields, 0..) |id, i| {
            if (i != 0) try requireEqual(b, out);
            const field = try queue.normalized(try queue.q.typeOf(id), a.args);
            const x = try b.borrow(left, arm, @intCast(i), field, ts);
            const y = try b.borrow(right, arm, @intCast(i), field, ts);
            const args = try ts.list(&.{ .of(.ty, field), .of(.ty, field) });
            const item = try ts.make(.{ .fn_def = .{ .def = f.def, .args = args } });
            const start: u32 = @intCast(b.operands.items.len);
            try b.operands.appendSlice(b.a, &.{ .{ .copy = .of(x) }, .{ .copy = .of(y) } });
            try b.end(.{ .call = .{
                .callee = .{ .constant = .{ .ty = item, .value = .zero_sized } },
                .args = .{ .start = start, .len = 2 },
                .dest = out,
                .target = @fromBackingInt(@intCast(b.blocks.items.len + 1)),
                .unwind = b.unwind,
            } });
        }
        try b.end(.return_);
    }
    try b.finish(queue, key, 2);
}
