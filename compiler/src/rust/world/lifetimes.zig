//! The lifetimes that the head of an item leaves out, and what each stands for: its own, or the one of a parameter.
//! Not listed: the lifetime that `dyn Trait` has by default, and those of closures, which their bodies infer.
const std = @import("std");
const ids = @import("../ids.zig");
const ty = @import("../types/ty.zig");
const tree = @import("../syntax/tree.zig");
const modes = @import("../names/modes.zig");
const generics = @import("../items/generics.zig");
const mapChildren = @import("../types/fold.zig").mapChildren;
const Bodies = @import("bodies.zig").Bodies;
const Def = ids.Def;
const S = []const u8;

const Said = struct { text: S, known: bool = true };
const own: Said = .{ .text = "its own" };
/// It is chosen anew at each call of the function that the type describes.
const inner: Said = .{ .text = "of the inner function type" };

/// Includes the lifetime parameter that a holder leaves out.
pub fn of(b: *Bodies, owner: u32, d: Def) !void {
    const q = b.q;
    var w: Walk = .{ .b = b, .d = d, .owner = owner, .t = &q.source(d).tree };
    switch (q.node(d)) {
        .item_fn => |f| {
            w.dry = true;
            try w.node(f.ret, own);
            w.dry = false;
            const leaves = w.any;
            const sig = if (leaves and generics.modes(q, d)) try q.signature(d) else null;
            const inputs: []const ty.Arg = if (sig) |x| b.ts.items(b.ts.get(x.sig).sig.tys) else &.{};
            const paths = modes.at(q.fact(d, .shell), q.bufferOf(d));
            for (try q.active(d, f.params), 0..) |p, i| {
                var outer = own;
                if (i + 1 < inputs.len) {
                    const k = b.ts.get(inputs[i].term());
                    if (k == .ref and sig.?.elided == k.ref.region) outer = .{ .text = "shared with the result" };
                }
                const node = w.t.get(p);
                if (node == .param_self) {
                    const x = node.param_self;
                    if (x.by_ref == .yes) {
                        if (x.lifetime.unwrap()) |token| try w.name(token, outer) else try w.say(w.t.token(p), outer);
                    } else try w.node(x.ty, own);
                } else if (node == .param) {
                    const x = node.param;
                    if (modes.through(x.mode, w.t, x.ty, paths)) {
                        try w.say(w.t.token(p), outer);
                    } else if (x.ty != .none and w.t.tag(x.ty) == .ty_ref) {
                        const r = w.t.as(.ty_ref, x.ty);
                        if (r.lifetime.unwrap()) |token| {
                            try w.name(token, outer);
                        } else {
                            try w.say(w.t.token(x.ty), outer);
                        }
                        try w.node(r.ty, own);
                        continue;
                    }
                    try w.node(x.ty, own);
                }
            }
            if (leaves) try w.node(f.ret, try output(b, d));
        },
        .item_struct, .item_union, .item_enum => {
            const g = try q.generics(d);
            if (g.count() == 0 or !g.at(0).synthetic or g.at(0).sort != .region) return;
            try w.say(w.t.token(q.column(d, .place).node), .{ .text = "hidden lifetime parameter" });
            for (q.children(d)) |child| {
                if (q.kind(child) == .variant) {
                    for (q.children(child)) |field| try w.field(field);
                } else try w.field(child);
            }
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
    const f = q.node(d).item_fn;
    const src = q.source(d);
    const t = &src.tree;
    var names: std.ArrayList(u8) = .empty;
    for (t.list(f.from), 0..) |n, i| {
        const source = t.as(.from_source, n);
        try names.appendSlice(b.a, if (i == 0) "of " else ", ");
        try names.appendSlice(b.a, q.text(src.tokens.text.at(@backingInt(source.name))));
        if (source.field.unwrap()) |field| {
            try names.append(b.a, '.');
            try names.appendSlice(b.a, q.text(src.tokens.text.at(@backingInt(field))));
        }
    }
    if (names.items.len != 0) return .{ .text = names.items };
    switch (b.ts.get(region)) {
        .re_static => return .{ .text = "'static" },
        .re_param => |x| return if (x.name == .empty)
            .{ .text = "of the impl's head" }
        else
            .{ .text = try b.a.dupe(u8, q.text(x.name)) },
        .re_bound => |x| for (q.children(d)) |child| {
            if (q.kind(child) != .param_lifetime) continue;
            const late = try generics.lateIndex(q, d, q.name(child)) orelse continue;
            if (late == x.index) return .{ .text = try b.a.dupe(u8, q.text(q.name(child))) };
        },
        else => return .{ .text = "a lifetime without a name", .known = false },
    }
    const shared = generics.modes(q, d);
    const inputs = b.ts.items(b.ts.get(sig.sig).sig.tys);
    for (try q.active(d, f.params), 0..) |p, i| {
        if (i + 1 >= inputs.len) break;
        var find: Find = .{ .ts = b.ts, .region = region };
        _ = try find.visit(inputs[i].term());
        if (!find.found) continue;
        try names.appendSlice(b.a, if (names.items.len == 0) "of " else ", ");
        const node = t.get(p);
        if (node == .param_self) {
            try names.appendSlice(b.a, "self");
        } else if (node == .param) {
            const pat = node.param.pat;
            if (pat != .none and t.tag(pat) == .pat_bind) {
                try names.appendSlice(b.a, q.text(src.tokens.text.at(@backingInt(t.as(.pat_bind, pat).name))));
            } else try names.print(b.a, "parameter {d}", .{i + 1});
        } else return error.ParameterSyntax;
        if (!shared) break;
    }
    if (names.items.len != 0) return .{ .text = names.items };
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

    fn field(w: *Walk, d: Def) !void {
        const q = w.b.q;
        if (q.kind(d) != .field) return;
        var child = w.*;
        child.d = d;
        child.t = &q.source(d).tree;
        try child.node(q.node(d).field.ty, .{ .text = "of the hidden lifetime parameter" });
    }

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
            inline .ty_ptr, .ty_paren, .ty_maybe, .ty_unsafe_binder, .ty_pattern => |x| try w.node(x.ty, what),
            inline .ty_slice, .ty_array => |x| try w.node(x.elem, what),
            inline .ty_record, .ty_tuple, .ty_union => |x| try w.list(x.elems, what),
            .ty_fails => |x| {
                try w.node(x.ok, what);
                try w.node(x.err, what);
            },
            inline .ty_impl, .ty_dyn => |x| try w.list(x.bounds, what),
            .ty_fn => |x| {
                try w.list(x.params, inner);
                try w.node(x.ret, inner);
            },
            inline .field, .param => |x| try w.node(x.ty, what),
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
