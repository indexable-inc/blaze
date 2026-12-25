//! Replace only drops that survived move analysis. A failed end takes a
//! non-unwinding copy of the remaining panic path, so no later end can fail.
const std = @import("std");
const g = @import("../graph.zig");
const ty = @import("../../types/ty.zig");
const carriers = @import("../try_exit.zig");
const Copies = @import("failure.zig").Copies;
const Ending = @import("../build/facts.zig").Facts.Ending;
const Drop = @FieldType(g.Terminator, "drop");
const T = ty.Ty;

/// Once the return place is written, all normal successors are leaving
/// the body. Before then a scope exit succeeds independently of its tail.
fn returning(a: std.mem.Allocator, b: *const g.Body) ![]bool {
    const ready = try a.alloc(bool, b.blocks.len);
    @memset(ready, false);
    var work: std.ArrayList(g.Block) = .empty;
    defer work.deinit(a);
    for (b.blocks, 0..) |block, i| {
        if (block.cleanup) continue;
        const r = block.statements;
        const assigned = for (b.statements[r.start..][0..r.len]) |stmt| {
            if (stmt == .assign and stmt.assign.place.local == .ret and stmt.assign.place.path.len == 0) break true;
        } else false;
        const t = block.terminator;
        if (assigned or (t == .call and t.call.dest.local == .ret and t.call.dest.path.len == 0)) {
            ready[i] = true;
            try work.append(a, @fromBackingInt(@as(u32, @intCast(i))));
        }
    }
    while (work.pop()) |id| {
        var next = @import("../order.zig").Next.of(b, id);
        while (next.next()) |to| {
            const i = @backingInt(to);
            if (ready[i] or b.blocks[i].cleanup) continue;
            ready[i] = true;
            try work.append(a, to);
        }
    }
    return ready;
}

pub fn lower(s: anytype, b: *const g.Body) !void {
    const count = b.blocks.len;
    const output = b.locals[0].ty;
    const carrier = if (s.facts.end_mode == .finish) try carriers.collect(try s.solving(), output) else null;
    const ready = if (carrier != null) try returning(s.a, b) else null;
    var copies: Copies = .{};
    // All abandon calls must be in place before copying a cleanup chain.
    for ([_]bool{ true, false }) |cleanup| {
        for (0..count) |i| {
            const block = s.blocks.items[i];
            if (block.cleanup != cleanup or block.terminator != .drop or block.terminator.drop.shell) continue;
            const d = block.terminator.drop;
            const value = try g.placeType(s.ts, s.locals.items, s.projections.items, d.place);
            const item = s.facts.endings.get(value) orelse continue;
            s.origin = block.origin;
            // The implementation itself discharges self.
            const receiver = s.b.owner == s.facts.end_receiver and
                @backingInt(d.place.local) == 1 and
                d.place.path.len == 0;
            const replacement: g.Terminator = if (receiver)
                .{ .goto = d.target }
            else if (cleanup or s.facts.end_mode == .abandon)
                try invoke(s, item.abandon, d, try s.fresh(.unit), d.target, d.unwind, cleanup)
            else
                try normal(s, &copies, item, d, output, if (ready != null and ready.?[i]) carrier else null);
            s.blocks.items[i].terminator = replacement;
        }
    }
}

fn invoke(
    s: anytype,
    method: T,
    d: Drop,
    dest: g.Place,
    target: g.Block,
    unwind: g.Unwind,
    cleanup: bool,
) !g.Terminator {
    var term = try call(s, method, d.place, dest, target, unwind);
    const t = try g.placeType(s.ts, s.locals.items, s.projections.items, d.place);
    const wanted = s.facts.endings.get(t).?.context orelse return term;
    const start = s.cursor();
    const context: g.Operand = if (wanted == T.unit)
        .{ .constant = .{ .ty = .unit, .value = .zero_sized } }
    else
        try s.contextOperand((d.with orelse return error.GapTeardownPart).call);
    try s.operands.append(s.a, context);
    term.call.args.len = 2;
    const statements = s.since(start);
    if (statements.len == 0) return term;
    return .{ .goto = try s.append(term, statements, cleanup) };
}

fn call(s: anytype, method: T, arg: g.Place, dest: g.Place, target: g.Block, unwind: g.Unwind) !g.Terminator {
    const at = std.math.cast(u32, s.operands.items.len) orelse return error.TooManyOperands;
    try s.operands.append(s.a, .{ .move = arg });
    return .{ .call = .{
        .callee = .{ .constant = .{ .ty = method, .value = .zero_sized } },
        .args = .{ .start = at, .len = 1 },
        .dest = dest,
        .target = target,
        .unwind = unwind,
    } };
}

fn payload(s: anytype, flow: g.Place, variant: u32, t: T) !g.Place {
    const at = std.math.cast(u32, s.projections.items.len) orelse return error.TooManyProjections;
    try s.projections.appendSlice(s.a, &.{ .{ .downcast = variant }, .{ .field = .{ .index = 0, .ty = t } } });
    return .{ .local = flow.local, .path = .{ .start = at, .len = 2 } };
}

fn branch(
    s: anytype,
    tr: carriers.Try,
    arg: g.Place,
    flow: g.Place,
    yes: g.Block,
    no: g.Block,
    unwind: g.Unwind,
) !g.Terminator {
    const at = std.math.cast(u32, s.targets.items.len) orelse return error.TooManyTargets;
    try s.targets.append(s.a, .{ .value = tr.proceed, .block = yes });
    const info = try s.solver.q.adt(s.ts.get(tr.flow).adt.def);
    const test_ = try s.dispatch(flow, .prim(info.repr.int orelse .isize), .{ .start = at, .len = 1 }, no, false);
    return call(s, tr.branch, arg, flow, test_, unwind);
}

fn normal(s: anytype, copies: *Copies, item: Ending, d: Drop, output: T, carrier: ?carriers.Try) !g.Terminator {
    const result = try s.fresh(item.result);
    if (carrier == null and item.err == T.never) return invoke(s, item.finish, d, result, d.target, d.unwind, false);
    const failed = try copies.route(s.a, &s.blocks, &s.targets, d.unwind, s.origin);
    var success = d.target;
    var failure = failed;
    var abandon: ?g.Block = null;
    var prepared: g.Place = undefined;
    var returned: g.Place = undefined;
    if (carrier) |tr| {
        returned = try s.fresh(tr.flow);
        prepared = try payload(s, returned, tr.proceed, tr.success);
        success = try s.append(try call(s, tr.from_output, prepared, .of(.ret), d.target, d.unwind), .{}, false);
        const residual = try payload(s, returned, tr.stop, tr.residual);
        const restore = try s.append(try call(s, tr.from_residual, residual, .of(.ret), failed, d.unwind), .{}, false);
        abandon = try s.append(
            try invoke(s, item.abandon, d, try s.fresh(.unit), restore, d.unwind, false),
            .{},
            false,
        );
    }
    var unwind = d.unwind;
    if (carrier) |tr| {
        if (s.facts.behavior.get(tr.success) == .drop) {
            const tail = try s.tail(d.unwind) orelse return error.InvalidLoweredTerminator;
            unwind = .{ .cleanup = try discard(s, prepared, tr.success, tail, .terminate, true) };
        }
    }
    if (item.err != T.never) {
        const tr = try carriers.collect(try s.solving(), item.result) orelse return error.GapOperatorSignature;
        const flow = try s.fresh(tr.flow);
        const residual = try payload(s, flow, tr.stop, tr.residual);
        const convert = s.solver.q.lang(.from_residual) orelse return error.MissingLangItem;
        const args = try s.ts.list(&.{ .of(.ty, output), .of(.ty, tr.residual) });
        const method = try s.ts.make(.{ .fn_def = .{ .def = convert, .args = args } });
        failure = try s.append(try call(s, method, residual, .of(.ret), failed, d.unwind), .{}, false);
        if (carrier) |outer| {
            if (s.facts.behavior.get(outer.success) == .drop) {
                failure = try discard(s, prepared, outer.success, failure, d.unwind, false);
            }
        }
        success = try s.append(try branch(s, tr, result, flow, success, failure, unwind), .{}, false);
    }
    const finish = try invoke(s, item.finish, d, result, success, unwind, false);
    const tr = carrier orelse return finish;
    const yes = try s.append(finish, .{}, false);
    const tail = try s.tail(d.unwind) orelse return error.InvalidLoweredTerminator;
    const rescue = try s.append(try invoke(s, item.abandon, d, try s.fresh(.unit), tail, .terminate, true), .{}, true);
    return branch(s, tr, .of(.ret), returned, yes, abandon.?, .{ .cleanup = rescue });
}

fn discard(s: anytype, place: g.Place, t: T, target: g.Block, unwind: g.Unwind, cleanup: bool) !g.Block {
    if (s.facts.end_parts.derived(t)) {
        // A prepared success can itself own several values. Both the normal
        // error path and the panic path must abandon every live field.
        const start = s.blocks.items.len;
        const head = try s.append(.{ .drop = .{ .place = place, .target = target, .unwind = unwind } }, .{}, cleanup);
        try s.expand(start);
        for (s.blocks.items[start..]) |*block| {
            if (block.terminator != .drop) continue;
            const d = block.terminator.drop;
            const value = try g.placeType(s.ts, s.locals.items, s.projections.items, d.place);
            const item = s.facts.endings.get(value) orelse continue;
            block.terminator = try invoke(s, item.abandon, d, try s.fresh(.unit), d.target, d.unwind, block.cleanup);
        }
        return head;
    }
    const d: Drop = .{ .place = place, .target = target, .unwind = unwind };
    const term: g.Terminator = if (s.facts.endings.get(t)) |item|
        try invoke(s, item.abandon, d, try s.fresh(.unit), target, unwind, cleanup)
    else
        .{ .drop = d };
    return s.append(term, .{}, cleanup);
}
