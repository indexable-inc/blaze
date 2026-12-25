//! A code argument is evaluated where an ordinary argument would be observed.
//! The incoming count is the prefix of parameters already called. Every edge
//! into a block must agree, so one pass in reverse postorder suffices.
const std = @import("std");
const hir = @import("../body/hir.zig");
const g = @import("graph.zig");
const ty = @import("../types/ty.zig");
const Map = @import("../map.zig").Map;
const order = @import("order.zig");
const effects = @import("effects.zig");
const Fault = @import("fault.zig").Fault;

fn writes(b: *const g.Body, place: g.Place) bool {
    for (b.projection(place)) |p| if (p == .deref) return true;
    return false;
}

fn pure(ts: ty.Types, q: anytype, b: *const g.Body, op: g.Operand) !bool {
    const t = try g.operandType(ts, b.locals, b.projections, op);
    if (ts.tag(t) == .fn_ptr) return ts.get(ts.get(t).fn_ptr.sig).sig.flags.pure;
    if (ts.tag(t) != .fn_def) return false;
    const d = ts.get(t).fn_def.def;
    if (q.kind(d) != .fn_ and q.kind(d) != .assoc_fn) return false;
    return try @import("../items/effects.zig").declared(q, d, false) == 0;
}

pub fn check(
    a: std.mem.Allocator,
    ts: ty.Types,
    q: anytype,
    h: *const hir.Body,
    closures: []const @import("../body/typed.zig").Closure,
    b: *const g.Body,
) !?Fault {
    if (comptime !@import("../body/written.zig").known(@TypeOf(q))) return null;
    if (h.params.len == 0) return null;
    var params: Map(hir.Local, u32) = .empty;
    defer params.deinit(a);
    for (h.params, 0..) |pat, i| {
        if (!q.codeParam(h.owner, i)) continue;
        const p = h.pats[@backingInt(pat)];
        if (p != .bind) return .{ .code = .code_once, .origin = h.pat_origins[@backingInt(pat)] };
        try params.put(a, p.bind.local, params.count());
    }
    if (params.count() == 0) return null;
    // A named generic may implement Fn or Copy. An alias or capture could
    // call it again outside this graph, even after a valid direct call.
    for (closures) |cl| {
        for (cl.captures) |capture| {
            if (params.contains(capture.local))
                return .{ .code = .code_once, .origin = h.locals[@backingInt(capture.local)].origin };
        }
    }
    // Use the resolved binding. A shadow with the same spelling cannot pay
    // for a call, and a nested closure has its own graph.
    var calls: Map(hir.Origin, u32) = .empty;
    defer calls.deinit(a);
    var direct: Map(hir.Expr, void) = .empty;
    defer direct.deinit(a);
    for (h.exprs, h.expr_origins) |e, at| {
        if (e != .call) continue;
        const target = h.exprs[@backingInt(e.call.callee)];
        if (target == .local) {
            if (params.get(target.local)) |index| {
                try direct.put(a, e.call.callee, {});
                try calls.put(a, at, index);
            }
        }
    }
    for (h.exprs, h.expr_origins, 0..) |e, at, i| {
        if (e == .local and params.contains(e.local) and !direct.contains(@fromBackingInt(@as(u32, @intCast(i)))))
            return .{ .code = .code_once, .origin = at };
    }
    const sorted = try order.Order.init(a, b);
    defer sorted.deinit(a);
    const incoming = try a.alloc(?u32, sorted.blocks.len);
    defer a.free(incoming);
    @memset(incoming, null);
    incoming[0] = 0;
    for (sorted.blocks, 0..) |id, pos| {
        var count = incoming[pos] orelse continue;
        const block = b.blocks[@backingInt(id)];
        const once: Fault = .{ .code = .code_once, .origin = block.origin };
        const effect: Fault = .{ .code = .code_effect, .origin = block.origin };
        const pending = count < params.count();
        if (pending) {
            const r = block.statements;
            for (b.statements[r.start..][0..r.len], r.start..) |st, i| {
                if (try effects.state(null, b, st) or (st == .assign and writes(b, st.assign.place)) or
                    (st == .set_discriminant and writes(b, st.set_discriminant.place)))
                    return .{ .code = .code_effect, .origin = b.statement_origins[i] };
            }
        }
        const end = block.terminator;
        switch (end) {
            inline .call, .tail_call => |call| {
                if (pending and effects.globals(b, call.args)) return effect;
                if (calls.get(block.origin)) |index| {
                    if (index != count) return once;
                    count += 1;
                } else if (pending and !try pure(ts, q, b, call.callee)) return effect;
                if (count < params.count() and (end == .tail_call or end.call.target == null)) return once;
            },
            .goto, .false_edge, .false_unwind => {},
            .switch_int => |s| if (pending and effects.global(s.value)) return effect,
            .drop => |drop| if (pending) {
                const local = @backingInt(drop.place.local);
                if (local > 0 and local <= h.params.len and q.codeParam(h.owner, local - 1)) return once;
                return effect;
            },
            .yield, .assert => if (pending) return effect,
            .return_, .unreachable_, .unwind_resume, .unwind_terminate, .canceled => if (pending) return once,
        }
        var next = order.Next.of(b, id);
        while (next.next()) |dest| {
            // Only the first edge of a false terminator is executable.
            if (next.at > 1 and (end == .false_edge or end == .false_unwind)) break;
            if (b.blocks[@backingInt(dest)].cleanup) continue;
            const to = sorted.at[@backingInt(dest)];
            if (incoming[to]) |previous| if (previous != count) return once;
            if (to <= pos and count < params.count()) return effect;
            incoming[to] = count;
        }
    }
    return null;
}
