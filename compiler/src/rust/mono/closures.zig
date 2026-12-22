//! After borrow checking, a zero or one-field environment has the ABI of
//! its contents. Keep the closure identity in function keys.
const std = @import("std");
const rust = @import("../mod.zig");
const T = rust.ty.Term;
const A = std.mem.Allocator;
const g = rust.graph;
const Child = struct { body: g.Body, signature: T };

pub const Family = struct {
    items: std.AutoHashMapUnmanaged(T, Child) = .empty,
    envs: std.AutoHashMapUnmanaged(T, T) = .empty,

    pub fn add(self: *Family, a: A, ts: rust.ty.Types, typed: *const rust.typed.Typed, children: []const g.Body) !void {
        var captures: std.AutoHashMapUnmanaged(rust.ids.Def, []const rust.typed.Capture) = .empty;
        defer captures.deinit(a);
        for (typed.closures) |info| try captures.put(a, info.def, info.captures);
        for (children) |child| {
            if (child.args == 0 or child.locals.len <= child.args) return error.InvalidClosureBody;
            const receiver = ts.get(child.locals[1].ty);
            if (receiver != .ref) return error.GapOwnedClosure;
            const closure = ts.get(receiver.ref.ty);
            if (closure != .closure or closure.closure.def != child.owner) return error.InvalidClosureReceiver;
            const key = try ts.make(.{ .fn_def = .{ .def = child.owner, .args = closure.closure.args } });
            if (self.items.contains(key)) continue;
            const fields = captures.get(child.owner) orelse return error.GapClosureInfo;
            const env = switch (fields.len) {
                0 => T.unit,
                1 => fields[0].ty,
                else => return error.GapMultiCapture,
            };
            try self.envs.put(a, receiver.ref.ty, env);
            const parts = try a.alloc(rust.ty.Arg, child.args + 1);
            for (parts[0..child.args], child.locals[1..][0..child.args]) |*arg, local| arg.* = .of(.ty, try self.physical(ts, local.ty));
            parts[child.args] = .of(.ty, try self.physical(ts, child.locals[0].ty));
            const sig = try ts.make(.{ .sig = .{ .tys = try ts.list(parts), .flags = .{}, .abi = .empty } });
            // A scoring lane drops the parent's arena before visiting the child.
            var body = child;
            if (child.promoted.len != 0 or child.asms.len != 0) return error.GapClosureData;
            inline for (.{ "locals", "blocks", "statements", "statement_origins", "operands", "targets", "annotations" }) |field| {
                const slice = @field(child, field);
                @field(body, field) = try a.dupe(std.meta.Elem(@TypeOf(slice)), slice);
            }
            const paths = try a.alloc(g.Projection, child.projections.len + 2);
            @memcpy(paths[0..child.projections.len], child.projections);
            @memset(paths[child.projections.len..], .deref);
            body.projections = paths;
            try self.items.put(a, key, .{ .body = body, .signature = sig });
        }
    }

    pub fn physical(self: *Family, ts: rust.ty.Types, t: T) !T {
        if (self.envs.count() == 0) return t;
        if (self.envs.get(t)) |env| return env;
        const k = ts.get(t);
        if (k == .ref) {
            var r = k.ref;
            r.ty = self.envs.get(r.ty) orelse return t;
            return ts.make(.{ .ref = r });
        }
        return t;
    }

    pub fn place(self: *Family, ts: rust.ty.Types, b: g.Body, p: g.Place) !g.Place {
        if (p.path.len < 2 or @backingInt(p.local) != 1 or b.args == 0) return p;
        const r = ts.get(b.locals[1].ty);
        if (r != .ref or !self.envs.contains(r.ref.ty)) return p;
        if (ts.get(r.ref.ty).closure.def != b.owner) return p;
        const path = b.projection(p);
        if (path[0] != .deref or path[1] != .field or path[1].field.index != 0) return error.GapCaptureProjection;
        var result = p;
        if (path.len == 2) result.path.len = 1 else if (path[2] == .deref and path.len == 3) {
            // Keep one dereference for the environment and one for the borrow.
            result.path = .{ .start = @intCast(b.projections.len - 2), .len = 2 };
        } else return error.GapCaptureProjection;
        return result;
    }
};
