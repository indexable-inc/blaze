//! The lifetimes that the head of an item leaves out, and what each stands for: its own, or the one of a parameter.
//! Not listed: the lifetime that `dyn Trait` has by default, and those of closures, which their bodies infer.
const std = @import("std");
const ids = @import("../ids.zig");
const ty = @import("../types/ty.zig");
const tree = @import("../syntax/tree.zig");
const generics = @import("../items/generics.zig");
const mapChildren = @import("../types/fold.zig").mapChildren;
const Bodies = @import("bodies.zig").Bodies;
const Def = ids.Def;
const S = []const u8;

const Said = struct { text: S, known: bool = true };
const own: Said = .{ .text = "its own" };
/// It is chosen anew at each call of the function that the type describes.
const inner: Said = .{ .text = "of the inner function type" };

/// Lists those of `d`, a function, an impl, a constant or a static.
pub fn of(b: *Bodies, owner: u32, d: Def) !void {
    const q = b.q;
    var w: Walk = .{ .b = b, .d = d, .owner = owner, .t = &q.source(d).tree };
    switch (q.node(d)) {
        .item_fn => |f| {
            for (try q.active(d, f.params)) |p| switch (w.t.get(p)) {
                .param_self => |x| {
                    if (x.by_ref == .yes) {
                        if (x.lifetime.unwrap()) |token| try w.name(token, own) else try w.say(w.t.token(p), own);
                    } else try w.node(x.ty, own);
                },
                .param => |x| try w.node(x.ty, own),
                else => {},
            };
            // One without anything left out needs no signature.
            w.dry = true;
            try w.node(f.ret, own);
            w.dry = false;
            if (w.any) try w.node(f.ret, try output(b, d));
        },
        .item_impl => |x| {
            try w.node(x.trait, own);
            try w.node(x.self, own);
        },
        inline .item_const, .item_static => |x| try w.node(x.ty, .{ .text = "'static" }),
        else => {},
    }
}

/// What a lifetime that the output of `d` leaves out stands for.
fn output(b: *Bodies, d: Def) !Said {
    const q = b.q;
    const sig = try q.signature(d);
    const region = sig.elided orelse return .{ .text = "nothing it could borrow from", .known = false };
    switch (b.ts.get(region)) {
        .re_static => return .{ .text = "'static" },
        .re_param => |x| return if (x.name == .empty) .{ .text = "of the impl's head" } else .{ .text = try b.a.dupe(u8, q.text(x.name)) },
        .re_bound => |x| for (q.children(d)) |child| {
            if (q.kind(child) != .param_lifetime) continue;
            const late = try generics.lateIndex(q, d, q.name(child)) orelse continue;
            if (late == x.index) return .{ .text = try b.a.dupe(u8, q.text(q.name(child))) };
        },
        else => return .{ .text = "a lifetime without a name", .known = false },
    }
    const f = q.node(d).item_fn;
    const t = &q.source(d).tree;
    const inputs = b.ts.items(b.ts.get(sig.sig).sig.tys);
    for (try q.active(d, f.params), 0..) |p, i| {
        if (i + 1 >= inputs.len) break;
        var find: Find = .{ .ts = b.ts, .region = region };
        _ = try find.visit(inputs[i].term());
        if (!find.found) continue;
        return switch (t.get(p)) {
            .param_self => .{ .text = "of self" },
            .param => |x| if (x.pat != .none and t.tag(x.pat) == .pat_bind)
                .{ .text = try std.fmt.allocPrint(b.a, "of {s}", .{q.text(q.source(d).tokens.text.at(@backingInt(t.as(.pat_bind, x.pat).name)))}) }
            else
                .{ .text = try std.fmt.allocPrint(b.a, "of parameter {d}", .{i + 1}) },
            else => return error.ParameterSyntax,
        };
    }
    return .{ .text = "of a parameter", .known = false };
}

const Find = struct {
    ts: ty.Types,
    region: ty.Term,
    found: bool = false,
    nesting: u32 = 0,

    pub fn visit(f: *Find, t: ty.Term) (ty.Error || error{TooDeep})!ty.Term {
        if (t == f.region) f.found = true;
        if (f.found) return t;
        if (f.nesting == 256) return error.TooDeep;
        f.nesting += 1;
        defer f.nesting -= 1;
        return switch (f.ts.get(t)) {
            // Regions count from another binder there.
            .fn_ptr, .dynamic => t,
            else => mapChildren(f.ts, t, f),
        };
    }
};

const Walk = struct {
    b: *Bodies,
    d: Def,
    owner: u32,
    t: *const tree.Tree,
    /// Only find out whether there are any.
    dry: bool = false,
    any: bool = false,

    fn say(w: *Walk, token: tree.Token, what: Said) !void {
        w.any = true;
        if (w.dry) return;
        const b = w.b;
        try b.rows.append(b.a, .{ .fact = .{
            .owner = @fromBackingInt(w.owner),
            .name = .lifetime,
            .token = b.position(w.owner, b.q.bufferOf(w.d), @backingInt(token)),
            .value = .{ .text = if (what.known) what.text else "" },
            .why = .{ .text = if (what.known) "" else what.text },
            .known = what.known,
        } });
    }

    fn name(w: *Walk, token: tree.Token, what: Said) !void {
        const text = w.b.q.text(w.b.q.source(w.d).tokens.text.at(@backingInt(token)));
        if (std.mem.eql(u8, text, "'_")) try w.say(token, what);
    }

    fn list(w: *Walk, nodes: tree.List, what: Said) anyerror!void {
        for (w.t.list(nodes)) |n| try w.node(n, what);
    }

    fn node(w: *Walk, n: tree.Index, what: Said) anyerror!void {
        if (n == .none) return;
        switch (w.t.get(n)) {
            .ty_ref => |x| {
                if (x.lifetime.unwrap()) |token| try w.name(token, what) else try w.say(w.t.token(n), what);
                try w.node(x.ty, what);
            },
            .lifetime => try w.name(w.t.token(n), what),
            .bound_outlives => |x| try w.name(x.lifetime, what),
            inline .ty_ptr, .ty_paren, .ty_unsafe_binder, .ty_pattern, .ty_via => |x| try w.node(x.ty, what),
            inline .ty_slice, .ty_array => |x| try w.node(x.elem, what),
            inline .ty_tuple, .ty_union => |x| try w.list(x.elems, what),
            inline .ty_impl, .ty_dyn => |x| try w.list(x.bounds, what),
            .ty_fn => |x| {
                try w.list(x.params, inner);
                try w.node(x.ret, inner);
            },
            .param => |x| try w.node(x.ty, what),
            .paren_args => |x| {
                try w.list(x.inputs, inner);
                try w.node(x.output, inner);
            },
            .ty_macro => try w.say(w.t.token(n), .{ .text = "a macro gives the type", .known = false }),
            .ty_path => |x| try w.node(x.path, what),
            .bound_trait => |x| try w.node(x.path, what),
            .path => |x| {
                try w.node(x.qself, what);
                const segments = w.t.list(x.segments);
                if (segments.len != 0 and generics.omitted(w.b.q, w.d, n) != 0) {
                    const r = w.b.q.path(w.d, n).?;
                    try w.say(w.t.token(segments[segments.len - r.unresolved - 1]), what);
                }
                for (segments) |s| try w.node(w.t.as(.segment, s).args, what);
            },
            .angle_args => |x| try w.list(x.args, what),
            .assoc_eq => |x| {
                try w.node(x.args, what);
                try w.node(x.value, what);
            },
            .assoc_bound => |x| {
                try w.node(x.args, what);
                try w.list(x.bounds, what);
            },
            else => {},
        }
    }
};
