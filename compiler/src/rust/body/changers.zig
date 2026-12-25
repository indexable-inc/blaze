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

/// A call on self.field may borrow the field mutably without spelling &mut.
/// Only use the signature when the field's type identifies a single method.
fn mutableReceiver(
    q: anytype,
    adt: ids.Def,
    b: *const hir.Body,
    call: @FieldType(hir.Node, "method"),
    target: ids.Symbol,
) !bool {
    const receiver = b.exprs[@backingInt(call.receiver)];
    if (receiver != .field or !reaches(b, call.receiver, target)) return false;
    var base = b.exprs[@backingInt(receiver.field.value)];
    if (base == .unary and base.unary.op == .deref) base = b.exprs[@backingInt(base.unary.value)];
    if (base != .local) return false;
    for ((try q.adt(adt)).variants[0].fields) |f| {
        if (try fieldName(q, adt, f) != receiver.field.name) continue;
        const ts = q.types;
        const value = ts.get(try q.typeOf(f));
        if (value != .adt) return false;
        const items = q.inherentItems(.{ .def = value.adt.def }, call.name);
        if (items.len != 1 or q.kind(items[0]) != .assoc_fn) return false;
        const sig = try q.signature(items[0]);
        if (!sig.has_self) return false;
        const first = ts.get(ts.items(ts.field(sig.sig, .sig, .tys))[0].term());
        return first == .ref and first.ref.mutability == .mut;
    }
    return false;
}

fn changes(q: anytype, adt: ids.Def, b: *const hir.Body, target: ids.Symbol) !bool {
    for (b.exprs) |n| {
        if (n == .assign and reaches(b, n.assign.lhs, target)) return true;
        if (n == .assign_op and reaches(b, n.assign_op.lhs, target)) return true;
        if (n == .borrow and n.borrow.mutability == .mut and reaches(b, n.borrow.value, target)) return true;
        if (n == .method and try mutableReceiver(q, adt, b, n.method, target)) return true;
    }
    for (b.passes) |p| if (p.kind == .changed and reaches(b, p.expr, target)) return true;
    return false;
}

pub fn fieldName(q: anytype, adt: ids.Def, field: ids.Def) !ids.Symbol {
    if (field == ids.Def.none) return .empty;
    const name = q.name(field);
    if (name != .empty) return name;
    for ((try q.adt(adt)).variants) |v| {
        for (v.fields, 0..) |f, i| {
            if (f != field) continue;
            var buf: [20]u8 = undefined;
            return q.symbol(try std.fmt.bufPrint(&buf, "{d}", .{i}));
        }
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
            const home = q.bodySource(method);
            const f = q.node(method).item_fn;
            if (f.body == .none or q.source(method).tree.tag(f.body) == .lazy_body) continue;
            var arena: std.heap.ArenaAllocator = .init(a);
            defer arena.deinit();
            const b = try @import("lower/mod.zig").lower(arena.allocator(), home, method, q.db.symbols);
            if (!try changes(q, adt, &b, target)) continue;
            if (out.items.len != 0) try out.appendSlice(a, ", ");
            try out.appendSlice(a, q.text(q.name(method)));
        }
    }
    return try out.toOwnedSlice(a);
}
