//! A closure body takes its environment before the user parameters. Capture
//! paths identify fields in that environment even when a binding is shadowed.
const std = @import("std");
const IdMap = @import("../../map.zig").Map;
const hir = @import("../../body/hir.zig");
const typed = @import("../../body/typed.zig");
const g = @import("../graph.zig");
const ty = @import("../../types/ty.zig");
const fold = @import("../../types/fold.zig");
const Facts = @import("facts.zig").Facts;
const T = ty.Ty;
/// A captured place is built on a stand-in for the variable that it starts
/// at. `rewrite` then puts the environment's fields in the stand-ins' place.
pub const Environment = struct {
    record: *const typed.Closure,
    ty: T,
    /// The body is the future of a call. So many captures are its arguments, and move into bindings of their own.
    binds: usize = 0,
    /// Those of them that the source writes on a closure, whose own body says nothing about their types.
    params: []const hir.Param = &.{},
    stand: std.array_hash_map.Auto(hir.Local, ?g.Local) = .empty,

    pub fn init(a: std.mem.Allocator, ts: ty.Types, record: *const typed.Closure, t: T) !Environment {
        var env = Environment{
            .record = record,
            .ty = if (consumed(record))
                t
            else
                try ts.make(.{ .ref = .{
                    .ty = t,
                    .mutability = if (record.kind == .fn_mut) .mut else .not,
                    .region = .re_erased,
                } }),
        };
        for (record.captures) |cap| {
            const entry = try env.stand.getOrPut(a, cap.local);
            if (entry.found_existing and cap.path.len == 0) return error.DuplicateCapture;
            entry.value_ptr.* = null;
        }
        return env;
    }

    /// The body gets the environment itself, not a reference to it.
    fn consumed(record: *const typed.Closure) bool {
        return record.kind == .fn_once or record.coroutine != null;
    }

    fn field(env: *const Environment, s: anytype, idx: usize) !g.Place {
        const place = try env.slot(s, idx);
        return if (env.record.captures[idx].mode == .by_ref) try s.project(place, .deref) else place;
    }

    /// The environment's own field: for a capture by reference, that reference.
    pub fn slot(env: *const Environment, s: anytype, idx: usize) !g.Place {
        const receiver = g.Place.of(@fromBackingInt(1));
        const base = if (consumed(env.record)) receiver else try s.project(receiver, .deref);
        return s.project(base, .{ .field = .{ .index = @intCast(idx), .ty = env.record.captures[idx].ty } });
    }

    pub fn lookup(env: *Environment, s: anytype, l: hir.Local) !g.Place {
        const entry = try env.stand.getOrPut(s.a, l);
        const stand = entry.value_ptr;
        // Not captured: only a place that `_` looks at is left out.
        if (!entry.found_existing) stand.* = null;
        if (stand.* == null) {
            for (env.record.captures, 0..) |cap, i| {
                if (cap.local == l and cap.path.len == 0) return try env.field(s, i);
            }
        }
        if (stand.* == null) {
            stand.* = try s.local(
                s.t.local_ty[@backingInt(l)],
                false,
                s.h.locals[@backingInt(l)].name,
                s.h.locals[@backingInt(l)].origin,
            );
        }
        return .of(stand.*.?);
    }

    pub fn rewrite(env: *Environment, s: anytype) !void {
        var stands: IdMap(g.Local, hir.Local) = .empty;
        for (env.stand.keys(), env.stand.values()) |l, stand| if (stand) |v| try stands.put(s.a, v, l);
        if (stands.count() == 0) return;
        var w: Rewrite(@TypeOf(s)) = .{ .env = env, .s = s, .stands = stands };
        for (s.statements.items) |*x| if (x.* == .mention) {
            // `_` captures nothing.
            x.mention = w.place(x.mention) catch |e|
                if (e == error.GapCapturePath) .of(@fromBackingInt(1)) else return e;
        } else if (x.* == .assign and x.assign.value == .ref and x.assign.value.ref.kind == .fake) {
            // A guard relies on this pointer. When only what is behind it was captured, the closure has
            // no way to change it, and its own reference stands for it.
            const from = &x.assign.value.ref.place;
            from.* = try w.guarded(from.*);
            const t = try g.placeType(s.ts, s.locals.items, s.projections.items, from.*);
            const borrowed = try s.ts.make(.{ .ref = .{ .region = .re_erased, .ty = t, .mutability = .not } });
            s.locals.items[@backingInt(x.assign.place.local)].ty = borrowed;
        } else try w.visit(x);
        for (s.blocks.items) |*x| try w.visit(&x.terminator);
        for (s.operands.items) |*x| try w.visit(x);
    }
};

fn Rewrite(comptime S: type) type {
    return struct {
        env: *const Environment,
        s: S,
        stands: IdMap(g.Local, hir.Local),
        done: IdMap(g.Place, g.Place) = .empty,

        fn visit(w: *@This(), x: anytype) anyerror!void {
            const V = std.meta.Child(@TypeOf(x));
            if (V == g.Place) {
                x.* = try w.place(x.*);
            } else if (V == g.Rvalue and x.* == .unary and x.unary.op == .ptr_metadata and x.unary.value == .copy) {
                x.unary.value = .{ .copy = try w.pointer(x.unary.value.copy) };
            } else switch (@typeInfo(V)) {
                .@"struct" => |info| if (info.layout == .auto)
                    inline for (comptime std.meta.fieldNames(V)) |name| try w.visit(&@field(x, name)),
                .@"union" => switch (x.*) {
                    inline else => |*v| if (@TypeOf(v.*) != void) try w.visit(v),
                },
                .optional => if (x.*) |*v| try w.visit(v),
                else => {},
            }
        }

        fn place(w: *@This(), p: g.Place) !g.Place {
            const local = w.stands.get(p.local) orelse return p;
            if (w.done.get(p)) |known| return known;
            for (w.env.record.captures, 0..) |cap, i| {
                if (cap.local != local or !w.along(cap.path, p)) continue;
                var out = try w.env.field(w.s, i);
                for (p.path.start + cap.path.len..p.path.start + p.path.len) |at| {
                    out = try w.s.project(out, w.s.projections.items[at]);
                }
                try w.done.put(w.s.a, p, out);
                return out;
            }
            // Nothing captured covers all of this place.
            return error.GapCapturePath;
        }

        /// Whether `p` starts with the steps of `path`.
        fn along(w: *const @This(), path: @FieldType(typed.Capture, "path"), p: g.Place) bool {
            if (path.len > p.path.len) return false;
            return for (path, p.path.start..) |step, at| {
                const have = w.s.projections.items[at];
                if (switch (step) {
                    .deref => have != .deref,
                    .field => |f| f.variant != 0 or have != .field or have.field.index != f.index,
                }) break false;
            } else true;
        }

        /// The pointer that a guard relies on. When the closure captured only something behind it, through however
        /// many pointers, it has no way to change this one, and its own reference stands for it.
        fn guarded(w: *@This(), p: g.Place) !g.Place {
            return w.place(p) catch |err| {
                const local = w.stands.get(p.local) orelse return err;
                if (err == error.GapCapturePath) {
                    for (w.env.record.captures, 0..) |cap, i| {
                        if (cap.local != local or cap.mode != .by_ref or cap.path.len <= p.path.len) continue;
                        if (cap.path[p.path.len] == .deref and w.along(cap.path[0..p.path.len], p)) {
                            return w.env.slot(w.s, i);
                        }
                    }
                }
                return err;
            };
        }

        /// The pointer that a length is read from. When the closure captured what is
        /// behind it by reference, that reference points at the same value, and the pointer is not there.
        fn pointer(w: *@This(), p: g.Place) !g.Place {
            return w.place(p) catch |err| {
                const local = w.stands.get(p.local) orelse return err;
                if (err == error.GapCapturePath) {
                    for (w.env.record.captures, 0..) |cap, i| {
                        if (cap.local != local or cap.mode != .by_ref or cap.path.len <= p.path.len) continue;
                        if (cap.path[p.path.len] != .deref or !w.along(cap.path[0..p.path.len], p)) continue;
                        // Of the fields behind the pointer, only its last can be the slice.
                        const slice = w.s.ts.tag(w.s.ts.get(cap.ty).ref.ty) == .slice;
                        if (cap.path.len == p.path.len + 1 or slice) return w.env.slot(w.s, i);
                    }
                }
                return err;
            };
        }
    };
}

pub fn emit(s: anytype, e: usize, t: T, d: g.Place, o: hir.Origin) anyerror!void {
    const value = s.ts.get(t);
    const kind: g.Aggregate = switch (value) {
        inline .closure, .coroutine_closure => |cl| .{ .closure = .{
            .def = cl.def,
            .args = cl.args,
            .written = s.annotations.of(e),
        } },
        .coroutine => |cl| .{ .coroutine = .{ .def = cl.def, .args = cl.args } },
        else => return error.GapClosureType,
    };
    const def = switch (kind) {
        inline .closure, .coroutine => |cl| cl.def,
        else => unreachable,
    };
    const info = s.t.closures[s.facts.closures.get(def) orelse return error.GapClosureInfo];
    const start = std.math.cast(u32, s.operands.items.len) orelse return error.TooManyOperands;
    for (info.captures) |cap| {
        var p = try s.bound(cap.local);
        for (cap.path) |step| p = try s.project(p, switch (step) {
            .deref => .deref,
            .field => |f| if (f.variant != 0)
                return error.GapCapturePath
            else
                .{ .field = .{ .index = f.index, .ty = f.ty } },
        });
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
    try s.assign(
        d,
        .{ .aggregate = .{ .kind = kind, .fields = .{ .start = start, .len = @intCast(info.captures.len) } } },
        o,
    );
}

pub fn child(
    a: std.mem.Allocator,
    ts: ty.Types,
    h: *const hir.Body,
    t: *const typed.Typed,
    e: usize,
    overflow: bool,
    facts: Facts,
) !g.Body {
    const cl = h.exprs[e].closure;
    const info = &t.closures[facts.closures.get(cl.def) orelse return error.GapClosureInfo];
    const sig = ts.items(ts.get(info.signature.sig).sig.tys);
    const late = try a.alloc(ty.Arg, info.signature.regions);
    @memset(late, .of(.region, .re_erased));
    const output = try fold.erase(ts, try fold.open(ts, sig[sig.len - 1].term(), try ts.list(late)));
    const params = try a.alloc(hir.Pat, cl.params.len);
    for (params, cl.params) |*p, arg| p.* = arg.pat;
    var view = h.*;
    view.params = params;
    view.owner = cl.def;
    view.value = cl.body;
    var env = try Environment.init(a, ts, info, t.expr_ty[e]);
    var out = try @import("mod.zig").inner(a, ts, &view, t, output, overflow, facts, &env);
    out.frozen = try frozen(a, info, &facts);
    return out;
}

pub fn frozen(a: std.mem.Allocator, record: *const typed.Closure, facts: *const Facts) ![]const bool {
    const out = try a.alloc(bool, record.captures.len);
    for (out, record.captures) |*x, cap| x.* = cap.mode == .by_value and !facts.mutable[@backingInt(cap.local)];
    return out;
}
