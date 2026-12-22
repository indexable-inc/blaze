//! A closure body takes its environment before the user parameters. Capture
//! paths identify fields in that environment even when a binding is shadowed.
const std = @import("std");
const IdMap = @import("../../map.zig").Map;
const hir = @import("../../body/hir.zig");
const typed = @import("../../body/typed.zig");
const g = @import("../graph.zig");
const ty = @import("../../types/ty.zig");
const ids = @import("../../ids.zig");
const Facts = @import("facts.zig").Facts;
const T = ty.Ty;
const Key = struct { local: hir.Local, field: ?u32 };
const Index = IdMap(Key, u32);
pub const Environment = struct {
    record: *const typed.Closure,
    ty: T,
    index: Index = .empty,

    pub fn init(a: std.mem.Allocator, ts: ty.Types, record: *const typed.Closure, t: T) !Environment {
        var env = Environment{ .record = record, .ty = if (record.kind == .fn_once) t else try ts.make(.{ .ref = .{ .ty = t, .mutability = if (record.kind == .fn_mut) .mut else .not, .region = .re_erased } }) };
        for (record.captures, 0..) |cap, i| {
            const entry = try env.index.getOrPut(a, try key(cap));
            if (entry.found_existing) return error.DuplicateCapture;
            entry.value_ptr.* = @intCast(i);
        }
        return env;
    }
    pub fn lookup(env: *const Environment, s: anytype, e: hir.Expr) anyerror!?g.Place {
        const i = @backingInt(e);
        const k: Key = switch (s.h.exprs[i]) {
            .local => |l| .{ .local = l, .field = null },
            .path => if (s.t.resolution[i] == .local) .{ .local = s.t.resolution[i].local, .field = null } else return null,
            .field => |f| blk: {
                const res = s.t.resolution[@backingInt(f.value)];
                if (res != .local or s.t.resolution[i] != .field) return null;
                break :blk .{ .local = res.local, .field = s.t.resolution[i].field };
            },
            else => return null,
        };
        const idx = env.index.get(k) orelse return null;
        const cap = env.record.captures[idx];
        const receiver = g.Place.of(@fromBackingInt(1));
        const base = if (env.record.kind == .fn_once) receiver else try s.project(receiver, .deref);
        const field = try s.project(base, .{ .field = .{ .index = idx, .ty = cap.ty } });
        return if (cap.mode == .by_ref) try s.project(field, .deref) else field;
    }
};
fn key(cap: typed.Capture) !Key {
    if (cap.path.len == 0) return .{ .local = cap.local, .field = null };
    if (cap.path.len != 1 or cap.path[0] != .field or cap.path[0].field.variant != 0) return error.GapCapturePath;
    return .{ .local = cap.local, .field = cap.path[0].field.index };
}
pub fn copyable(s: anytype, t: T, depth: u32) anyerror!bool {
    const def = s.ts.get(t).closure.def;
    const info = s.t.closures[s.facts.closures.get(def) orelse return error.GapClosureInfo];
    var copy = true;
    for (info.captures) |cap| {
        if (cap.mode == .by_ref and cap.mode.by_ref != .shared) copy = false;
        if (cap.mode == .by_value and !try s.copyable(cap.ty, depth + 1)) {
            if (s.facts.behavior.get(cap.ty) != .move) return error.GapOwnedCaptureDrop;
            copy = false;
        }
    }
    return copy;
}
pub fn emit(s: anytype, t: T, d: g.Place, o: hir.Origin) anyerror!void {
    const value = s.ts.get(t);
    const kind: g.Aggregate = switch (value) {
        .closure => |cl| .{ .closure = .{ .def = cl.def, .args = cl.args } },
        .coroutine => |cl| .{ .coroutine = .{ .def = cl.def, .args = cl.args } },
        else => return error.GapClosureType,
    };
    const def = if (value == .closure) value.closure.def else value.coroutine.def;
    const info = s.t.closures[s.facts.closures.get(def) orelse return error.GapClosureInfo];
    const start = std.math.cast(u32, s.operands.items.len) orelse return error.TooManyOperands;
    for (info.captures) |cap| {
        const k = try key(cap);
        var p = g.Place.of(s.map[@backingInt(k.local)] orelse return error.GapCaptureLocal);
        if (k.field) |idx| {
            const field_ty = if (cap.mode == .by_ref) s.ts.get(cap.ty).ref.ty else cap.ty;
            p = try s.project(p, .{ .field = .{ .index = idx, .ty = field_ty } });
        }
        const v: g.Operand = switch (cap.mode) {
            .by_value => try s.read(cap.ty, p),
            .by_ref => |mode| blk: {
                const tmp = try s.temp(cap.ty, o);
                s.region += 1;
                try s.assign(tmp, .{ .ref = .{ .region = @fromBackingInt(s.region), .kind = switch (mode) {
                    .shared => .shared,
                    .mutable => .mutable,
                    .unique_immutable => .unique_capture,
                }, .place = p } }, o);
                break :blk try s.read(cap.ty, tmp);
            },
        };
        try s.operands.append(s.a, v);
    }
    try s.assign(d, .{ .aggregate = .{ .kind = kind, .fields = .{ .start = start, .len = @intCast(info.captures.len) } } }, o);
}

pub fn child(a: std.mem.Allocator, ts: ty.Types, h: *const hir.Body, t: *const typed.Typed, e: usize, edition: ids.Edition, overflow: bool, facts: Facts) !g.Body {
    const cl = h.exprs[e].closure;
    const info = &t.closures[facts.closures.get(cl.def) orelse return error.GapClosureInfo];
    const sig = ts.items(ts.get(info.signature.sig).sig.tys);
    const output = sig[sig.len - 1].term();
    if (ts.tag(output) == .ref) return error.GapClosureReturnRegions;
    const params = try a.alloc(hir.Pat, cl.params.len);
    for (params, cl.params) |*p, arg| p.* = arg.pat;
    var view = h.*;
    view.params = params;
    view.owner = cl.def;
    view.value = cl.body;
    const env = try Environment.init(a, ts, info, t.expr_ty[e]);
    return @import("mod.zig").inner(a, ts, &view, t, output, edition, overflow, facts, &env);
}
