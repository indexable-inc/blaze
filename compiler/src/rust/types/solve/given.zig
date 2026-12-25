//! The written candidate search has finished. Prove only the requested operation.
const ty = @import("../ty.zig");
const query = @import("../query.zig");
const fold = @import("../fold.zig");
const solve = @import("root.zig");
const Given = @import("../../names/attrs.zig").Given;
const Def = @import("../../ids.zig").Def;
const T = ty.Term;

fn parts(s: anytype, tr: Def, t: T, op: Given) !T {
    const arg = ty.Arg.of(.ty, t);
    return s.traitGoal(tr, try s.ts.list(if (op == .compare) &.{ arg, arg } else &.{arg}));
}

fn resource(s: anytype, t: T, depth: usize) anyerror!?bool {
    if (depth >= @import("../../nesting.zig").limit) return null;
    const k = s.ts.get(t);
    if (k == .ptr or k == .fn_ptr) return true;
    if (k == .infer or k == .alias) return null;
    if (k == .adt) return (try s.q.adt(k.adt.def)).flags.unsafe_cell;
    if (k == .array) return resource(s, k.array.elem, depth + 1);
    if (k == .tuple) {
        for (s.ts.items(k.tuple.elems)) |arg| {
            if (try resource(s, arg.term(), depth + 1) orelse return null) return true;
        }
    }
    return false;
}

fn parameter(ts: ty.Types, t: T, index: u32) bool {
    const k = ts.get(t);
    return k == .param and k.param.index == index;
}

/// Never manufacture a function with an ABI other than the one promised by the trait.
fn accepts(s: anytype, tr: Def, op: Given) !bool {
    const info = try s.q.trait(tr);
    if (info.flags.unsafe_ or info.flags.auto) return false;
    var found = false;
    for (info.items) |item| {
        if (s.q.kind(item) != .assoc_fn) return false;
        if (s.q.node(item).item_fn.body != .none) continue;
        if (found or op == .marker) return false;
        found = true;
        const sig = try s.q.signature(item);
        if (!sig.has_self or sig.suspends()) return false;
        const ts = s.ts;
        const shape = ts.get(sig.sig).sig;
        if (shape.abi != .empty or shape.flags.variadic or shape.flags.is_unsafe) return false;
        const count: u32 = if (op == .compare or op == .hash_fields) 2 else 1;
        if ((try s.q.generics(item)).count() != count) return false;
        const all = ts.items(shape.tys);
        const arity: usize = if (op == .duplicate) 2 else 3;
        if (all.len != arity) return false;
        const recv = ts.get(all[0].term());
        if (recv != .ref or recv.ref.mutability != .not or !parameter(ts, recv.ref.ty, 0)) return false;
        const output = all[arity - 1].term();
        if (op == .duplicate) {
            if (!parameter(ts, output, 0)) return false;
            continue;
        }
        const other = ts.get(all[1].term());
        if (other != .ref) return false;
        if (op == .compare and (other.ref.mutability != .not or !parameter(ts, other.ref.ty, 1) or output != T.bool)) {
            return false;
        }
        if (op == .hash_fields and
            (other.ref.mutability != .mut or !parameter(ts, other.ref.ty, 1) or output != T.unit))
        {
            return false;
        }
        if (op == .format and other.ref.mutability != .mut) return false;
    }
    return found or op == .marker;
}

pub fn prove(s: anytype, goal: T, tr: Def, args: T, a: @FieldType(ty.Kind, "adt"), op: Given) anyerror!solve.Result {
    const ts = s.ts;
    const items = ts.items(args);
    const fail = solve.no(goal);
    if (items.len != @as(usize, if (op == .compare) 2 else 1)) return fail;
    if (op == .compare and
        (items[1].sort != .ty or !try @import("../relate.zig").eq(s.table, items[0].term(), items[1].term())))
    {
        return fail;
    }
    const adt = try s.q.adt(a.def);
    if (adt.sealed or adt.kind == .union_ or adt.flags.unsafe_fields) return fail;
    if (!try accepts(s, tr, op)) return fail;
    if (op == .duplicate) {
        const marks = try s.q.marks(a.def);
        if (marks.contains(.linear) or marks.contains(.must_handle)) return fail;
        if (s.q.lang(.drop)) |drop| {
            var candidates = s.q.implsOf(s.table.home, drop, query.SelfKey.of(ts, items[0].term()));
            while (candidates.next()) |id| {
                const target = ts.get((try s.q.impl(id)).self);
                if (target == .adt and target.adt.def == a.def) return fail;
            }
        }
    }
    for (try s.q.superPredicates(tr)) |pred| {
        const r = try s.prove(try @import("bounds.zig").implied(ts, ts.get(goal).is_trait, pred));
        if (r.status != .yes) return r;
    }
    if (op == .hash_fields and adt.kind == .enum_ and adt.variants.len > 1) {
        const r = try s.require(tr, .prim(adt.repr.int orelse .isize));
        if (r.status != .yes) return r;
    }
    const frame = s.stack.?;
    frame.fields = true;
    defer frame.fields = false;
    var result = solve.yes;
    for (adt.variants) |v| {
        for (v.fields) |id| {
            var field = try s.asCompared(try fold.subst(ts, try s.q.typeOf(id), a.args));
            if (ts.flags(field).has_alias) {
                const r = try s.normalize(&field);
                if (r.status != .yes) return r;
            }
            const need = try parts(s, tr, field, op);
            const rejected: solve.Result = .{ .status = .no, .failed = need, .field = id };
            if (op == .duplicate and (try resource(s, field, 0) orelse return solve.ambiguous)) return rejected;
            if (adt.repr.pack != null and op != .marker) {
                const copy = s.q.lang(.copy) orelse return fail;
                const load = try s.traitGoal(copy, try ts.list(&.{.of(.ty, field)}));
                const proof = try s.prove(load);
                if (proof.status == .no) return .{ .status = .no, .field = id, .failed = load };
                if (proof.status != .yes) return proof;
            }
            const r = try s.prove(need);
            switch (r.status) {
                .yes => {},
                .no => return if (r.field != null) r else rejected,
                .ambiguous => result = r,
                .overflow => return r,
            }
        }
    }
    return result;
}
