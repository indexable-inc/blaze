//! What a body type can do with a loan. Bodies erase regions, so a type holds
//! loans when a region position occurs in it at all. A generic parameter
//! cannot: its argument outlives the call.
const std = @import("std");
const IdMap = @import("../../map.zig").Map;
const g = @import("../graph.zig");
const ty = @import("../../types/ty.zig");
const T = ty.Term;

pub const Shapes = struct {
    a: std.mem.Allocator,
    ts: ty.Types,
    b: *const g.Body,
    known: IdMap(T, bool) = .empty,

    pub fn holds(s: *Shapes, t: T) anyerror!bool {
        return s.walk(t, 0);
    }

    fn walk(s: *Shapes, t: T, depth: usize) anyerror!bool {
        if (depth >= 128) return error.Undecided;
        const args = switch (s.ts.get(t)) {
            .prim, .arbitrary_int, .foreign, .param, .fn_def, .fn_ptr, .err => return false,
            .ref, .dynamic, .closure, .coroutine, .coroutine_closure => return true,
            .ptr => |v| return s.walk(v.ty, depth + 1),
            .slice => |v| return s.walk(v.elem, depth + 1),
            .array => |v| return s.walk(v.elem, depth + 1),
            inline .pattern, .via => |v| return s.walk(v.ty, depth + 1),
            .tuple => |v| v.elems,
            .adt => |v| v.args,
            .alias => |v| if (v.kind == .opaque_) return true else v.args,
            else => return error.Undecided,
        };
        if (s.known.get(t)) |answer| return answer;
        const answer = for (s.ts.items(args)) |arg| switch (arg.sort) {
            .region => break true,
            .ty => if (try s.walk(arg.term(), depth + 1)) break true,
            .const_ => {},
        } else false;
        try s.known.put(s.a, t, answer);
        return answer;
    }

    /// No loan can be stored through a value of this type.
    pub fn readonly(s: *Shapes, t: T) anyerror!bool {
        if (!try s.holds(t)) return true;
        return switch (s.ts.get(t)) {
            .ref => |v| if (v.mutability == .mut) !try s.holds(v.ty) else s.readonly(v.ty),
            .slice => |v| s.readonly(v.elem),
            .array => |v| s.readonly(v.elem),
            .tuple => |v| for (s.ts.items(v.elems)) |arg| {
                if (!try s.readonly(arg.term())) break false;
            } else true,
            else => false,
        };
    }

    pub fn step(s: *Shapes, t: T, p: g.Projection) !T {
        return switch (p) {
            .field => |f| f.ty,
            .downcast, .subslice => t,
            .index, .constant_index => switch (s.ts.get(t)) {
                inline .array, .slice => |v| v.elem,
                else => error.Undecided,
            },
            .deref => switch (s.ts.get(t)) {
                inline .ref, .ptr => |v| v.ty,
                // An owned box: its contents belong to the place.
                .adt => |v| if (s.ts.items(v.args).len != 0 and s.ts.items(v.args)[0].sort == .ty) s.ts.items(v.args)[0].term() else error.Undecided,
                else => error.Undecided,
            },
        };
    }

    pub fn local(s: *Shapes, l: g.Local) T {
        return s.b.locals[@backingInt(l)].ty;
    }

    pub fn place(s: *Shapes, p: g.Place) !T {
        var t = s.local(p.local);
        for (s.b.projection(p)) |x| t = try s.step(t, x);
        return t;
    }

    /// Whether the place can be borrowed mutably.
    pub fn mutable(s: *Shapes, p: g.Place) !bool {
        var t = s.local(p.local);
        var root = s.b.locals[@backingInt(p.local)].mutable;
        var chain = true;
        for (s.b.projection(p)) |x| {
            if (x == .deref) switch (s.ts.get(t)) {
                .ref => |v| {
                    chain = chain and v.mutability == .mut;
                    root = chain;
                },
                .ptr => |v| {
                    chain = v.mutability == .mut;
                    root = chain;
                },
                else => {},
            };
            t = try s.step(t, x);
        }
        return root;
    }
};
