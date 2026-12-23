//! Suggestions for a sealed field error. Lowering resolves `self` even in a
//! macro. Asking for another method's checked body here could form a cycle.
const std = @import("std");
const ids = @import("../ids.zig");
const hir = @import("hir.zig");

/// A nested write to self.x.y changes x. A replacement of *self changes every field.
fn reaches(b: *const hir.Body, place: hir.Expr, target: ids.Symbol) bool {
    var e = place;
    var first: ids.Symbol = .empty;
    while (true) {
        const n = b.exprs[@backingInt(e)];
        if (n == .local) return b.locals[@backingInt(n.local)].kind == .self and
            (target == .empty or first == .empty or first == target);
        if (n == .field) {
            first = n.field.name;
            e = n.field.value;
        } else if (n == .index) {
            e = n.index.value;
        } else if (n == .unary and n.unary.op == .deref) {
            e = n.unary.value;
        } else return false;
    }
}

fn changes(b: *const hir.Body, target: ids.Symbol) bool {
    for (b.exprs) |n| {
        if (n == .assign and reaches(b, n.assign.lhs, target)) return true;
        if (n == .assign_op and reaches(b, n.assign_op.lhs, target)) return true;
        if (n == .borrow and n.borrow.mutability == .mut and reaches(b, n.borrow.value, target)) return true;
    }
    for (b.passes) |p| if (p.kind == .changed and reaches(b, p.expr, target)) return true;
    return false;
}

fn fieldName(q: anytype, adt: ids.Def, field: ids.Def) !ids.Symbol {
    if (field == ids.Def.none) return .empty;
    const name = q.name(field);
    if (name != .empty) return name;
    for ((try q.adt(adt)).variants[0].fields, 0..) |f, i| {
        if (f != field) continue;
        var buf: [20]u8 = undefined;
        return q.symbol(try std.fmt.bufPrint(&buf, "{d}", .{i}));
    }
    return error.FieldVisibility;
}

/// Pass Def.none for a constructor or update that sets the whole value.
pub fn names(a: std.mem.Allocator, q: anytype, adt: ids.Def, field: ids.Def) ![]const u8 {
    const target = try fieldName(q, adt, field);
    var out: std.ArrayList(u8) = .empty;
    errdefer out.deinit(a);
    for (q.inherentImpls(.{ .def = adt })) |impl| {
        if (impl.crate != adt.crate) continue;
        for (q.children(impl)) |method| {
            if (q.kind(method) != .assoc_fn) continue;
            q.whole(method);
            const f = q.node(method).item_fn;
            if (f.body == .none or q.source(method).tree.tag(f.body) == .lazy_body) continue;
            var arena: std.heap.ArenaAllocator = .init(a);
            defer arena.deinit();
            const b = try @import("lower/mod.zig").lower(arena.allocator(), q.db.crates[method.crate], method, q.db.symbols);
            if (!changes(&b, target)) continue;
            if (out.items.len != 0) try out.appendSlice(a, ", ");
            try out.appendSlice(a, q.text(q.name(method)));
        }
    }
    return try out.toOwnedSlice(a);
}
