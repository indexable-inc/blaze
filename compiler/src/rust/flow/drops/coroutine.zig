//! Resume ABI: (&mut frame, resume argument) -> bool. True yields; false finishes.
//! The caller pins the frame in place. Field 0 is the u32 state, field i+1
//! holds original local i (including return slot and preloaded arguments), and
//! the last field holds the yielded payload. Slots are compiler storage: only
//! read the payload on true or the return slot on false, before resuming.
//! State 0 enters, 1 completed, 2 running or poisoned, 3+ suspended.
const std = @import("std");
const g = @import("../graph.zig");
const validate = @import("../validate.zig").validate;
const ty = @import("../../types/ty.zig");
const Origin = @import("../../body/hir.zig").Origin;
const A = std.mem.Allocator;
const List = std.ArrayList;
const T = ty.Ty;
const state_ty = T.prim(.u32);
const frame: g.Local = @fromBackingInt(1);
const resume_input: g.Local = @fromBackingInt(2);

fn relocated(id: g.Block) g.Block {
    return @fromBackingInt(@backingInt(id) + 1);
}

fn index(n: usize) !u32 {
    return std.math.cast(u32, n) orelse error.CoroutineTooLarge;
}

fn payloadType(ts: ty.Types, b: *const g.Body, p: g.Place) !T {
    var t = b.locals[@backingInt(p.local)].ty;
    for (b.projection(p)) |proj| switch (proj) {
        .field => |f| t = f.ty,
        .deref => switch (ts.get(t)) {
            inline .ref, .ptr => |v| t = v.ty,
            else => return error.GapCoroutineDeref,
        },
        .index, .constant_index, .subslice, .downcast => return error.GapCoroutinePayloadProjection,
    };
    return t;
}

const Machine = struct {
    a: A,
    ts: ty.Types,
    b: *const g.Body,
    slots: []g.Place,
    blocks: List(g.BlockInfo) = .empty,
    statements: List(g.Statement) = .empty,
    origins: List(Origin) = .empty,
    projections: List(g.Projection) = .empty,
    targets: List(g.Target) = .empty,
    locals: List(g.LocalInfo) = .empty,
    operands: []g.Operand,
    origin: Origin,

    fn field(s: *Machine, i: usize, t: T) !g.Place {
        const start = try index(s.projections.items.len);
        try s.projections.appendSlice(s.a, &.{ .deref, .{ .field = .{ .index = try index(i), .ty = t } } });
        return .{ .local = frame, .path = .{ .start = start, .len = 2 } };
    }

    fn place(s: *Machine, p: g.Place) !g.Place {
        const slot = s.slots[@backingInt(p.local) + 1];
        if (p.path.len == 0) return slot;
        const steps = s.b.projection(p);
        const indices = try s.a.alloc(g.Local, steps.len);
        // An index has to be a local, not a field of the frame.
        for (steps, indices) |step, *at| if (step == .index) {
            at.* = @fromBackingInt(try index(s.locals.items.len));
            try s.locals.append(s.a, .{ .ty = .usize, .mutable = true, .origin = s.origin });
            try s.write(.of(at.*), .{ .copy = s.slots[@backingInt(step.index) + 1] }, s.origin);
        };
        const start = try index(s.projections.items.len);
        const n = try std.math.add(u32, p.path.len, 2);
        try s.projections.ensureUnusedCapacity(s.a, n);
        s.projections.appendSliceAssumeCapacity(s.projections.items[slot.path.start..][0..2]);
        for (steps, indices) |step, at| s.projections.appendAssumeCapacity(if (step == .index) .{ .index = at } else step);
        return .{ .local = frame, .path = .{ .start = start, .len = n } };
    }

    fn operand(s: *Machine, op: g.Operand) !g.Operand {
        return switch (op) {
            .copy => |p| .{ .copy = try s.place(p) },
            .move => |p| .{ .move = try s.place(p) },
            .constant => op,
        };
    }

    /// Where they are used: to read one can take a statement of its own.
    fn all(s: *Machine, r: g.Range) !void {
        for (s.b.operands[r.start..][0..r.len], s.operands[r.start..][0..r.len]) |op, *dst| dst.* = try s.operand(op);
    }

    fn value(s: *Machine, v: g.Rvalue) !g.Rvalue {
        var out = v;
        switch (out) {
            .use => |*x| x.* = try s.operand(x.*),
            inline .repeat, .cast, .unary => |*x| x.value = try s.operand(x.value),
            inline .ref, .raw_ref => |*x| x.place = try s.place(x.place),
            inline .binary, .checked, .unchecked => |*x| {
                x.lhs = try s.operand(x.lhs);
                x.rhs = try s.operand(x.rhs);
            },
            .discriminant => |*x| x.* = try s.place(x.*),
            .aggregate => |x| try s.all(x.fields),
            .thread_local, .size_of, .align_of, .runtime_check => {},
        }
        return out;
    }

    fn emit(s: *Machine, st: g.Statement, o: Origin) !void {
        try s.statements.append(s.a, st);
        try s.origins.append(s.a, o);
    }

    fn statement(s: *Machine, st: g.Statement, o: Origin) !void {
        s.origin = o;
        switch (st) {
            .assign => |x| try s.emit(.{ .assign = .{ .place = try s.place(x.place), .value = try s.value(x.value) } }, o),
            .set_discriminant => |x| try s.emit(.{ .set_discriminant = .{ .place = try s.place(x.place), .variant = x.variant } }, o),
            .assume => |op| try s.emit(.{ .assume = try s.operand(op) }, o),
            .copy_nonoverlapping => |x| try s.emit(.{ .copy_nonoverlapping = .{ .from = try s.operand(x.from), .to = try s.operand(x.to), .count = try s.operand(x.count) } }, o),
            // The frame owns storage across suspensions. Drop flags already
            // encode the initialization changes at each storage boundary.
            .storage_live, .storage_dead => {},
            .fake_read, .ascribe, .mention => return error.BorrowCheckArtifact,
        }
    }

    fn number(s: *Machine, t: T, n: u32) !g.Operand {
        const k = try s.ts.make(.{ .ct_int = .{ .ty = t, .w0 = n, .w1 = 0, .w2 = 0, .w3 = 0 } });
        return .{ .constant = .{ .ty = t, .value = .{ .term = k } } };
    }

    fn write(s: *Machine, p: g.Place, x: g.Operand, o: Origin) !void {
        try s.emit(.{ .assign = .{ .place = p, .value = .{ .use = x } } }, o);
    }

    fn set(s: *Machine, n: u32, o: Origin) !void {
        try s.write(s.slots[0], try s.number(state_ty, n), o);
    }

    fn relocateUnwind(u: *g.Unwind) void {
        if (u.* == .cleanup) u.cleanup = relocated(u.cleanup);
    }

    fn term(s: *Machine, t: g.Terminator, o: Origin, suspension: u32) !g.Terminator {
        var out = t;
        s.origin = o;
        switch (out) {
            .goto => |*x| x.* = relocated(x.*),
            .switch_int => |*x| {
                x.value = try s.operand(x.value);
                if (x.otherwise) |to| x.otherwise = relocated(to);
            },
            .return_, .canceled => {
                try s.set(1, o);
                try s.write(.of(.ret), try s.number(.bool, 0), o);
                return .return_;
            },
            .yield => |x| {
                try s.write(s.slots[s.slots.len - 1], try s.operand(x.value), o);
                try s.set(suspension, o);
                try s.write(.of(.ret), try s.number(.bool, 1), o);
                return .return_;
            },
            .drop => |*x| {
                x.place = try s.place(x.place);
                x.target = relocated(x.target);
                relocateUnwind(&x.unwind);
            },
            .call => |*x| {
                x.callee = try s.operand(x.callee);
                try s.all(x.args);
                x.dest = try s.place(x.dest);
                if (x.target) |to| x.target = relocated(to);
                relocateUnwind(&x.unwind);
            },
            .assert => |*x| {
                x.cond = try s.operand(x.cond);
                x.target = relocated(x.target);
                relocateUnwind(&x.unwind);
                switch (x.message) {
                    .bounds => |*m| {
                        m.len = try s.operand(m.len);
                        m.index = try s.operand(m.index);
                    },
                    .misaligned => |*m| {
                        m.required = try s.operand(m.required);
                        m.found = try s.operand(m.found);
                    },
                    .invalid_enum => |*m| m.* = try s.operand(m.*),
                    .overflow, .overflow_neg, .div_by_zero, .rem_by_zero, .null_pointer, .resumed_after_return, .resumed_after_panic, .resumed_after_drop => {},
                }
            },
            .tail_call => return error.GapCoroutineTailCall,
            .false_edge, .false_unwind => return error.BorrowCheckArtifact,
            .unwind_resume, .unwind_terminate, .unreachable_ => {},
        }
        return out;
    }

    fn finish(s: *Machine, start: u32, t: g.Terminator, o: Origin, cleanup: bool) !g.Block {
        const id = try index(s.blocks.items.len);
        try s.blocks.append(s.a, .{ .statements = .{ .start = start, .len = (try index(s.statements.items.len)) - start }, .origin = o, .terminator = t, .cleanup = cleanup });
        return @fromBackingInt(id);
    }

    fn target(s: *Machine, n: u32, b: g.Block) !void {
        try s.targets.append(s.a, .{ .value = n, .block = b });
    }

    /// `owned`: a coroutine that never ran still drops the captures, which are its first local.
    fn cancel(s: *Machine, owned: bool) !void {
        const o = s.b.blocks[0].origin;
        const base = try index(s.targets.items.len);
        var start = try index(s.statements.items.len);
        try s.set(1, o);
        try s.write(.of(.ret), try s.number(.bool, 0), o);
        const done = try s.finish(start, .return_, o, false);
        const unstarted = if (!owned) done else blk: {
            start = try index(s.statements.items.len);
            try s.set(2, o);
            break :blk try s.finish(start, .{ .drop = .{ .place = s.slots[2], .target = done, .unwind = .resume_ } }, o, false);
        };
        for (0..3) |n| try s.target(try index(n), if (n == 0) unstarted else done);
        for (s.b.blocks) |block| {
            if (block.terminator != .yield) continue;
            const n = (try index(s.targets.items.len)) - base;
            if (block.terminator.yield.on_drop) |to| {
                start = try index(s.statements.items.len);
                try s.set(2, block.origin);
                try s.target(n, try s.finish(start, .{ .goto = relocated(to) }, block.origin, false));
            } else try s.target(n, done);
        }
        const trap = try s.finish(try index(s.statements.items.len), .unreachable_, o, false);
        const r: g.Range = .{ .start = base, .len = (try index(s.targets.items.len)) - base };
        s.blocks.items[0] = .{ .origin = o, .statements = .{}, .terminator = .{ .switch_int = .{ .value = .{ .copy = s.slots[0] }, .ty = state_ty, .targets = r, .otherwise = trap } } };
    }

    fn dispatch(s: *Machine, task: bool) !void {
        const o = s.b.blocks[0].origin;
        const base = try index(s.targets.items.len);
        var start = try index(s.statements.items.len);
        // Mark running before executing any user code. Even an implicit
        // unwind out of a call leaves the frame poisoned.
        try s.set(2, o);
        if (task) try s.write(s.slots[s.b.args + 1], .{ .move = .of(resume_input) }, o);
        try s.target(0, try s.finish(start, .{ .goto = relocated(.entry) }, o, false));
        start = try index(s.statements.items.len);
        const trap = try s.finish(start, .unreachable_, o, false);
        const fail = try s.number(.bool, 0);
        for ([_]g.Terminator.Assert{ .resumed_after_return, .resumed_after_panic }, 1..) |msg, i| {
            const id = try s.finish(start, .{ .assert = .{ .cond = fail, .expected = true, .message = msg, .target = trap, .unwind = .resume_ } }, o, false);
            try s.target(try index(i), id);
        }
        for (s.b.blocks) |block| {
            if (block.terminator != .yield) continue;
            const y = block.terminator.yield;
            start = try index(s.statements.items.len);
            try s.set(2, block.origin);
            try s.write(try s.place(y.resume_arg), .{ .move = .of(resume_input) }, block.origin);
            const id = try s.finish(start, .{ .goto = relocated(y.resume_at) }, block.origin, false);
            try s.target((try index(s.targets.items.len)) - base, id);
        }
        const r: g.Range = .{ .start = base, .len = (try index(s.targets.items.len)) - base };
        s.blocks.items[0] = .{ .origin = o, .statements = .{}, .terminator = .{ .switch_int = .{ .value = .{ .copy = s.slots[0] }, .ty = state_ty, .targets = r, .otherwise = trap } } };
    }
};

fn checkCancellation(a: A, b: *const g.Body) !void {
    const seen = try a.alloc(bool, b.blocks.len);
    @memset(seen, false);
    var work: List(g.Block) = .empty;
    for (b.blocks) |block| if (block.terminator == .yield) {
        if (block.terminator.yield.on_drop) |target| try work.append(a, target);
    };
    while (work.pop()) |id| {
        const i = @backingInt(id);
        if (seen[i]) continue;
        seen[i] = true;
        // Unwind edges stay in cleanup blocks and cannot suspend.
        switch (b.blocks[i].terminator) {
            .goto => |to| try work.append(a, to),
            .switch_int => |sw| {
                if (sw.otherwise) |to| try work.append(a, to);
                for (b.targets[sw.targets.start..][0..sw.targets.len]) |row| try work.append(a, row.block);
            },
            inline .drop, .assert => |x| try work.append(a, x.target),
            .call => |x| if (x.target) |to| try work.append(a, to),
            .yield => return error.SuspendingCancellation,
            .return_, .canceled, .unreachable_, .unwind_resume, .unwind_terminate => {},
            .tail_call, .false_edge, .false_unwind => return error.GapCancellationTerminator,
        }
    }
}

pub const Pair = struct { resume_body: g.Body, drop_body: g.Body };

/// The cancellation entry takes only the frame, returning false on success.
/// Before the first resume it drops the captures when `owned`; later suspensions
/// use the checked graph's explicit on_drop targets.
pub fn pair(a: A, ts: ty.Types, b: *const g.Body, owned: bool) !Pair {
    return buildPair(a, ts, b, .inferred, owned);
}

pub fn generator(a: A, ts: ty.Types, b: *const g.Body, payload: T, owned: bool) !Pair {
    return buildPair(a, ts, b, .{ .generator = payload }, owned);
}

pub fn future(a: A, ts: ty.Types, b: *const g.Body, owned: bool) !Pair {
    if (b.args == 0 or b.args >= b.locals.len) return error.GapTaskContextType;
    const ctx = ts.get(b.locals[b.args].ty);
    if (ctx != .ref or ctx.ref.mutability != .mut) return error.GapTaskContextType;
    return buildPair(a, ts, b, .task, owned);
}

const Protocol = union(enum) { inferred, generator: T, task };

fn buildPair(a: A, ts: ty.Types, b: *const g.Body, protocol: Protocol, owned: bool) !Pair {
    try validate(b);
    try checkCancellation(a, b);
    return .{ .resume_body = try lower(a, ts, b, .resume_, protocol, false), .drop_body = try lower(a, ts, b, .cancel, protocol, owned) };
}

pub fn transform(a: A, ts: ty.Types, b: *const g.Body) !g.Body {
    return lower(a, ts, b, .standalone, .inferred, false);
}

fn lower(a: A, ts: ty.Types, b: *const g.Body, mode: enum { standalone, resume_, cancel }, protocol: Protocol, owned: bool) !g.Body {
    if (b.phase != .checked) return error.ExpectedCheckedCoroutine;
    try validate(b);
    if (b.spread) return error.GapCoroutineSpread;
    if (b.blocks.len >= std.math.maxInt(u32) - 4 or b.locals.len >= std.math.maxInt(u32) - 2) return error.CoroutineTooLarge;
    const task = protocol == .task;
    var input: ?T = switch (protocol) {
        .inferred => null,
        .generator => T.unit,
        .task => b.locals[b.args].ty,
    };
    var output: ?T = switch (protocol) {
        .inferred => null,
        .generator => |payload| payload,
        .task => T.unit,
    };
    for (b.blocks) |block| {
        if (block.terminator != .yield) continue;
        const y = block.terminator.yield;
        if (mode == .standalone and y.on_drop != null) return error.GapCoroutineCancellation;
        const arg = try payloadType(ts, b, y.resume_arg);
        const payload = switch (y.value) {
            .constant => |x| x.ty,
            .copy, .move => |p| try payloadType(ts, b, p),
        };
        if (input != null and (input.? != arg or output.? != payload)) return error.InconsistentSuspensionType;
        input = arg;
        output = payload;
    }
    const arg = input orelse return error.MissingSuspension;
    if (!task and arg != T.unit and ts.tag(arg) != .prim) return error.GapCoroutineResumeDrop;
    const o = b.blocks[0].origin;
    const slots = try a.alloc(g.Place, b.locals.len + 2);
    var s = Machine{ .a = a, .ts = ts, .b = b, .slots = slots, .operands = try a.dupe(g.Operand, b.operands), .origin = o };
    const fields = try a.alloc(ty.Arg, slots.len);
    for (slots, fields, 0..) |*slot, *f, i| {
        const t = if (i == 0) state_ty else if (i + 1 == slots.len) output.? else b.locals[i - 1].ty;
        f.* = .of(.ty, t);
        slot.* = try s.field(i, t);
    }
    const storage = try ts.make(.{ .tuple = .{ .elems = try ts.list(fields) } });
    const ptr = try ts.make(.{ .ref = .{ .region = .re_erased, .mutability = .mut, .ty = storage } });
    try s.locals.appendSlice(a, &.{
        .{ .ty = .bool, .mutable = true, .origin = o },
        .{ .ty = ptr, .mutable = false, .origin = o },
        .{ .ty = arg, .mutable = false, .origin = o },
    });
    for (b.targets) |x| try s.targets.append(a, .{ .block = relocated(x.block), .value = x.value });
    _ = try s.blocks.addOne(a);
    var n: u32 = 3;
    for (b.blocks) |block| {
        const start = try index(s.statements.items.len);
        const r = block.statements;
        for (b.statements[r.start..][0..r.len], b.statement_origins[r.start..][0..r.len]) |st, origin| try s.statement(st, origin);
        const t = try s.term(block.terminator, block.origin, n);
        if (block.terminator == .yield) n += 1;
        _ = try s.finish(start, t, block.origin, block.cleanup);
    }
    if (mode == .cancel) try s.cancel(owned) else try s.dispatch(task);
    var out = b.*;
    out.phase = .lowered;
    out.args = if (mode == .cancel) 1 else 2;
    out.locals = s.locals.items;
    // The flags of its drops are fields of the frame now.
    out.owing = std.math.maxInt(u32);
    out.blocks = s.blocks.items;
    out.statements = s.statements.items;
    out.statement_origins = s.origins.items;
    out.projections = s.projections.items;
    out.operands = s.operands;
    out.targets = s.targets.items;
    try validate(&out);
    return out;
}

test "rust.flow coroutine frame transfers yields, resume arguments, completion and poison" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const ts = ty.Types{ .global = try a.create(ty.Global) };
    try ts.global.init(a);
    const o: Origin = .{ .place = .{ .buffer = @fromBackingInt(0), .node = .none }, .token = @fromBackingInt(0) };
    const x = g.Place.of(@fromBackingInt(1));
    var blocks = [_]g.BlockInfo{
        .{ .origin = o, .statements = .{}, .terminator = .{ .yield = .{ .value = .{ .copy = x }, .resume_at = @fromBackingInt(1), .resume_arg = x, .on_drop = null } } },
        .{ .origin = o, .statements = .{ .len = 1 }, .terminator = .return_ },
    };
    const b: g.Body = .{
        .phase = .checked,
        .owner = .fromRaw(1),
        .args = 1,
        .locals = &.{ .{ .ty = .i32, .mutable = true, .origin = o }, .{ .ty = .i32, .mutable = true, .origin = o } },
        .blocks = &blocks,
        .statements = &.{.{ .assign = .{ .place = .of(.ret), .value = .{ .use = .{ .copy = x } } } }},
        .statement_origins = &.{o},
        .projections = &.{},
        .operands = &.{},
        .targets = &.{},
        .promoted = &.{},
        .asms = &.{},
        .annotations = &.{},
    };
    const out = try transform(a, ts, &b);
    try t.expectEqual(g.Phase.lowered, out.phase);
    try t.expectEqual(2, out.args);
    const storage = ts.get(out.locals[1].ty).ref.ty;
    const fields = ts.items(ts.get(storage).tuple.elems);
    try t.expectEqual(4, fields.len);
    try t.expectEqual(state_ty, fields[0].term());
    const sw = out.blocks[0].terminator.switch_int;
    try t.expectEqual(4, sw.targets.len);
    const entries = out.targets[sw.targets.start..][0..sw.targets.len];
    const first = out.blocks[@backingInt(entries[0].block)];
    try t.expectEqual(2, ts.get(out.statements[first.statements.start].assign.value.use.constant.value.term).ct_int.w0);
    const suspended = out.blocks[@backingInt(first.terminator.goto)];
    try t.expect(suspended.terminator == .return_);
    const save = out.statements[suspended.statements.start..][0..suspended.statements.len];
    try t.expectEqual(3, out.projection(save[0].assign.place)[1].field.index);
    try t.expectEqual(2, out.projection(save[0].assign.value.use.copy)[1].field.index);
    try t.expectEqual(3, ts.get(save[1].assign.value.use.constant.value.term).ct_int.w0);
    try t.expectEqual(1, ts.get(save[2].assign.value.use.constant.value.term).ct_int.w0);
    const resume_block = out.blocks[@backingInt(entries[3].block)];
    const load = out.statements[resume_block.statements.start + 1].assign;
    try t.expectEqual(resume_input, load.value.use.move.local);
    try t.expectEqual(2, out.projection(load.place)[1].field.index);
    const done = out.blocks[@backingInt(resume_block.terminator.goto)];
    const finish = out.statements[done.statements.start..][0..done.statements.len];
    try t.expectEqual(1, out.projection(finish[0].assign.place)[1].field.index);
    try t.expectEqual(1, ts.get(finish[1].assign.value.use.constant.value.term).ct_int.w0);
    try t.expectEqual(0, ts.get(finish[2].assign.value.use.constant.value.term).ct_int.w0);
    try t.expect(out.blocks[@backingInt(entries[1].block)].terminator.assert.message == .resumed_after_return);
    try t.expect(out.blocks[@backingInt(entries[2].block)].terminator.assert.message == .resumed_after_panic);
    blocks[0].terminator.yield.on_drop = .entry;
    try t.expectError(error.SuspendingCancellation, pair(a, ts, &b, false));
    blocks[0].terminator.yield.on_drop = @fromBackingInt(1);
    try t.expectError(error.GapCoroutineCancellation, transform(a, ts, &b));
    const both = try pair(a, ts, &b, false);
    const drop = both.drop_body;
    try t.expectEqual(1, drop.args);
    try t.expectEqual(out.locals[1].ty, drop.locals[1].ty);
    const dispatch = drop.blocks[0].terminator.switch_int;
    const cancel = drop.targets[dispatch.targets.start + 3].block;
    try t.expectEqual(2, @backingInt(drop.blocks[@backingInt(cancel)].terminator.goto));
}
