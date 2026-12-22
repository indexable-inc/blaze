//! How loans can move between the arguments and the result of one call, read
//! from the declared signature. A token is a region or a type parameter that
//! can hold a loan. An edge says that a value of one can become part of the
//! other. Local shapes never matter: the callee sees just its signature.
const std = @import("std");
const ids = @import("../../ids.zig");
const ty = @import("../../types/ty.zig");
const fold = @import("../../types/fold.zig");
const Shapes = @import("shapes.zig").Shapes;
const T = ty.Term;

/// `outer` is the region of a reference, `inner` everything below it. A
/// declared type that is no reference can turn out to be one: both are equal.
pub const Part = struct { outer: u64, inner: u64 };

pub const Tokens = struct {
    ts: ty.Types,
    shapes: *Shapes,
    /// The callee's type arguments.
    args: []const ty.Arg,
    terms: [64]T = undefined,
    edges: [64]u64 = @splat(0),
    len: usize = 0,
    /// An opaque result can capture anything.
    any: bool = false,
    /// Binders entered below the signature's own.
    binders: u32 = 0,

    fn bit(s: *Tokens, t: T) !u64 {
        for (s.terms[0..s.len], 0..) |known, i| if (known == t) return @as(u64, 1) << @intCast(i);
        if (s.len == 64) return error.Undecided;
        s.terms[s.len] = t;
        s.len += 1;
        return @as(u64, 1) << @intCast(s.len - 1);
    }

    fn flow(s: *Tokens, from: u64, to: u64) void {
        var set = from;
        while (set != 0) : (set &= set - 1) s.edges[@ctz(set)] |= to;
    }

    fn list(s: *Tokens, l: ty.List, depth: usize) !u64 {
        var mask: u64 = 0;
        for (s.ts.items(l)) |arg| mask |= try s.collect(arg.term(), depth + 1);
        return mask;
    }

    pub fn collect(s: *Tokens, t: T, depth: usize) anyerror!u64 {
        if (depth >= 64) return error.Undecided;
        switch (s.ts.get(t)) {
            .prim, .arbitrary_int, .foreign, .fn_def, .fn_ptr, .err => return 0,
            .ct_param, .ct_int, .ct_tree, .ct_str, .ct_unevaluated => return 0,
            .re_static, .re_erased, .re_param => return s.bit(t),
            .re_bound => |v| {
                if (v.depth < s.binders) return 0;
                return s.bit(try s.ts.make(.{ .re_bound = .{ .depth = v.depth - s.binders, .index = v.index } }));
            },
            .param => |p| {
                if (p.index < s.args.len) {
                    const arg = s.args[p.index];
                    if (arg.sort == .ty and !try s.shapes.holds(arg.term())) return 0;
                }
                return s.bit(t);
            },
            .ref => |v| {
                const region = try s.collect(v.region, depth + 1);
                const inner = try s.collect(v.ty, depth + 1);
                s.flow(inner, region);
                return region | inner;
            },
            .ptr => |v| return s.collect(v.ty, depth + 1),
            .slice => |v| return s.collect(v.elem, depth + 1),
            .array => |v| return s.collect(v.elem, depth + 1),
            inline .pattern, .via => |v| return s.collect(v.ty, depth + 1),
            .tuple => |v| return s.list(v.elems, depth),
            .adt => |v| {
                const mask = try s.list(v.args, depth);
                var regions: u64 = 0;
                for (s.ts.items(v.args)) |arg| if (arg.sort == .region) {
                    regions |= try s.collect(arg.term(), depth + 1);
                };
                s.flow(mask, regions);
                return mask;
            },
            .alias => |v| {
                if (v.kind == .opaque_) s.any = true;
                return s.list(v.args, depth);
            },
            .dynamic => |v| {
                const region = try s.collect(v.region, depth + 1);
                s.binders += 1;
                defer s.binders -= 1;
                const mask = try s.list(v.preds, depth);
                s.flow(mask, region);
                return mask | region;
            },
            .exists_trait => |v| return s.list(v.args, depth),
            .exists_projection => |v| return try s.list(v.args, depth) | try s.collect(v.term.term(), depth + 1),
            .exists_auto => return 0,
            else => return error.Undecided,
        }
    }

    pub fn part(s: *Tokens, t: T) !Part {
        const v = s.ts.get(t);
        const all = try s.collect(t, 0);
        if (v != .ref) return .{ .outer = all, .inner = all };
        return .{ .outer = try s.collect(v.ref.region, 0), .inner = try s.collect(v.ref.ty, 0) };
    }

    /// The bounds written on the callee and its parents. A trait bound can
    /// relate all of its arguments through the impl that satisfies it.
    pub fn bounds(s: *Tokens, q: anytype, callee: ids.Def) !void {
        s.binders += 1;
        defer s.binders -= 1;
        var d = callee;
        for (0..64) |_| {
            for (try q.predicates(d)) |p| switch (s.ts.get(p)) {
                .outlives_region => |v| s.flow(try s.collect(v.a, 0), try s.collect(v.b, 0)),
                .outlives_ty => |v| s.flow(try s.collect(v.ty, 0), try s.collect(v.region, 0)),
                .is_trait => |v| {
                    const mask = try s.list(v.args, 0);
                    s.flow(mask, mask);
                },
                .is_projection => |v| {
                    const mask = try s.list(v.args, 0) | try s.collect(v.term.term(), 0);
                    s.flow(mask, mask);
                },
                .const_has_type => {},
                else => return error.Undecided,
            };
            d = q.parent(d) orelse return;
            switch (q.kind(d)) {
                .impl, .trait, .fn_, .assoc_fn => {},
                else => return,
            }
        }
        return error.Undecided;
    }

    /// The caller's own bound chose the trait's arguments, with lifetimes
    /// that outlive its body.
    pub fn pin(s: *Tokens, q: anytype, trait: ids.Def) !void {
        for (s.ts.items(try q.identity(trait))[1..]) |arg| {
            if (arg.sort == .const_) continue;
            s.flow(try s.collect(arg.term(), 0), try s.bit(T.re_static));
        }
    }

    pub fn close(s: *Tokens) void {
        for (0..s.len) |i| s.edges[i] |= @as(u64, 1) << @intCast(i);
        for (0..s.len) |k| for (s.edges[0..s.len]) |*set| {
            if (set.* >> @intCast(k) & 1 != 0) set.* |= s.edges[k];
        };
    }

    /// Only after `close`.
    pub fn reach(s: *const Tokens, from: u64) u64 {
        var out: u64 = 0;
        var set = from;
        while (set != 0) : (set &= set - 1) out |= s.edges[@ctz(set)];
        return out;
    }

    pub fn static(s: *const Tokens) u64 {
        for (s.terms[0..s.len], 0..) |t, i| if (t == T.re_static) return @as(u64, 1) << @intCast(i);
        return 0;
    }
};

/// Whether a bound on the body's owner names one of its lifetimes. Bodies
/// erase lifetimes, so a call through the bound shows no sign of it.
pub fn pinned(ts: ty.Types, q: anytype, owner: ids.Def) !bool {
    var d = owner;
    for (0..64) |_| {
        switch (q.kind(d)) {
            .fn_, .assoc_fn, .impl, .trait => for (try q.predicates(d)) |p| {
                const args = switch (ts.get(p)) {
                    .is_trait => |v| v.args,
                    else => continue,
                };
                for (ts.items(args)[1..]) |arg| {
                    if (try fold.eraseFree(ts, arg.term()) != arg.term()) return true;
                }
            },
            else => {},
        }
        d = q.parent(d) orelse return false;
    }
    return error.Undecided;
}
