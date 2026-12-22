//! Unsizing through structs. A `CoerceUnsized` impl changes one field, and after enough structs that
//! field is a pointer, the only thing that the back end casts.
const g = @import("../flow/graph.zig");
const fold = @import("../types/fold.zig");
const T = @import("../types/ty.zig").Term;
const Rewrite = @import("intrinsics.zig").Rewrite;

const Field = struct { from: T, to: T, kind: enum { same, marker, changed } };

fn wrapped(queue: anytype, t: T) bool {
    return queue.ts.tag(t) == .adt;
}

fn fields(queue: anytype, from: T, to: T) ![]const Field {
    const ts = queue.ts;
    if (!wrapped(queue, from) or ts.get(from).adt.def != ts.get(to).adt.def) return error.InvalidUnsize;
    const def = try queue.layout.items.adt(ts.get(from).adt.def);
    if (def.kind != .struct_ or def.variants.len != 1) return error.InvalidUnsize;
    const out = try queue.scratch.alloc(Field, def.variants[0].fields.len);
    var changed: usize = 0;
    for (def.variants[0].fields, out) |id, *f| {
        f.* = .{ .from = try fieldType(queue, id, from), .to = try fieldType(queue, id, to), .kind = .same };
        if (f.from == f.to) continue;
        const marker = wrapped(queue, f.to) and (try queue.layout.items.adt(ts.get(f.to).adt.def)).flags.phantom_data;
        f.kind = if (marker) .marker else .changed;
        changed += @intFromBool(!marker);
    }
    if (changed != 1) return error.InvalidUnsize;
    return out;
}

fn fieldType(queue: anytype, id: anytype, t: T) !T {
    const plain = try fold.erase(queue.ts, try queue.layout.fieldType(id, queue.ts.get(t).adt.args));
    // Registers the layouts that a cast of this field asks for.
    return queue.concrete(plain, T.no_args);
}

/// The two pointers inside the values, or the values themselves.
pub fn pointers(queue: anytype, from: T, to: T) ![2]T {
    var pair = [2]T{ from, to };
    while (wrapped(queue, pair[1])) for (try fields(queue, pair[0], pair[1])) |f| if (f.kind == .changed) {
        pair = .{ f.from, f.to };
        break;
    };
    return pair;
}

fn value(r: *Rewrite, queue: anytype, block: *g.BlockInfo, op: g.Operand, to: T) anyerror!g.Rvalue {
    if (!wrapped(queue, to)) return .{ .cast = .{ .kind = .unsize, .value = op, .ty = to } };
    const parts = try fields(queue, try r.typeOf(op), to);
    const at = try r.home(block, op);
    const ops = try r.a.alloc(g.Operand, parts.len);
    for (parts, ops, 0..) |f, *out, i| {
        if (f.kind == .marker) {
            out.* = .{ .constant = .{ .ty = f.to, .value = .zero_sized } };
            continue;
        }
        const p = try r.extend(at, &.{.{ .field = .{ .index = @intCast(i), .ty = f.from } }});
        out.* = if (op == .copy) .{ .copy = p } else .{ .move = p };
        if (f.kind == .changed) out.* = .{ .move = try r.temporary(block, f.to, try value(r, queue, block, out.*, f.to)) };
    }
    const first: u32 = @intCast(r.operands.items.len);
    try r.operands.appendSlice(r.a, ops);
    const adt = r.ts.get(to).adt;
    return .{ .aggregate = .{ .kind = .{ .adt = .{ .def = adt.def, .variant = 0, .args = adt.args } }, .fields = .{ .start = first, .len = @intCast(ops.len) } } };
}

fn target(queue: anytype, st: g.Statement) ?T {
    if (st != .assign or st.assign.value != .cast) return null;
    const c = st.assign.value.cast;
    return if (c.kind == .unsize and wrapped(queue, c.ty)) c.ty else null;
}

/// Spells out each cast of a struct in the block as casts of pointers.
pub fn expand(r: *Rewrite, queue: anytype, block: *g.BlockInfo) !void {
    const old = block.statements;
    const seen = if (r.started) r.statements.items else r.b.statements;
    for (seen[old.start..][0..old.len]) |st| {
        if (target(queue, st) != null) break;
    } else return;
    try r.start();
    block.statements = .{ .start = @intCast(r.statements.items.len), .len = 0 };
    const origin = block.origin;
    defer block.origin = origin;
    for (old.start..old.start + old.len) |i| {
        const st = r.statements.items[i];
        block.origin = r.origins.items[i];
        try r.push(block, if (target(queue, st)) |to| .{ .assign = .{ .place = st.assign.place, .value = try value(r, queue, block, st.assign.value.cast.value, to) } } else st);
    }
}
