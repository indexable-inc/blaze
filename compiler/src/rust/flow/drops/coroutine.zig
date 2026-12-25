//! A coroutine becomes the two functions that others call on it, and the frame that both work on.
//! Resuming is `Future::poll` or `Iterator::next` itself, with the type the trait gives it, so nothing
//! stands between a caller and the machine. The other function ends a coroutine, whatever its state.
//! The frame is the coroutine's own type. Field 0 is the state: 0 has not started, 1 returned,
//! 2 runs now or was left by a panic, and from 3 on it waits at one suspension each. Field 1 is what
//! it captured. The rest are the locals that some suspension keeps. Every other local lives in
//! registers or on the stack of one call, because no resumption reads what it held before.
const std = @import("std");
const g = @import("../graph.zig");
const validate = @import("../validate.zig").validate;
const ty = @import("../../types/ty.zig");
const Origin = @import("../../body/hir.zig").Origin;
const A = std.mem.Allocator;
const List = std.ArrayList;
const T = ty.Ty;
const Def = @import("../../ids.zig").Def;
const math = std.math;

/// The smallest integer that holds each state, as in rustc: programs assert the size of a future.
fn stateType(states: u32) T {
    return .prim(if (states <= 1 << 8) .u8 else if (states <= 1 << 16) .u16 else .u32);
}

/// What a coroutine captured, in its own body.
const captured = 1;
/// States that no suspension owns.
const fixed = 3;

const frame: g.Local = @fromBackingInt(1);

fn relocated(id: g.Block) g.Block {
    return @fromBackingInt(@backingInt(id) + 1);
}

fn index(n: usize) !u32 {
    return math.cast(u32, n) orelse error.CoroutineTooLarge;
}

/// Where a local of the body is now.
const Home = union(enum) { frame: g.Place, local: g.Local };
/// One variant of the enum that a resumption returns.
pub const Variant = struct { def: Def, index: u32 };
/// What a resumption returns: `Ready` and `Pending`, or `Some` and `None`.
pub const Answer = struct {
    ty: T,
    yields: Variant,
    returns: Variant,
    /// Whether the yielded value and the returned one are in the answer.
    carries: struct { yielded: bool, returned: bool },
    /// The type that a caller passes the frame by, and how it leads there.
    receiver: T,
    path: []const g.Projection,
    /// A task passes its context to every resumption.
    context: ?T,
    /// The coroutine in the source, which is where one that cannot go on panics.
    origin: Origin,
};

const Machine = struct {
    a: A,
    ts: ty.Types,
    b: *const g.Body,
    homes: []const Home,
    state: g.Place,
    state_ty: T,
    /// To the frame, from the first argument.
    path: []const g.Projection,
    /// For an index that lives in the frame, the local that a projection can name.
    indices: []const g.Local,
    answer: ?Answer,
    blocks: List(g.BlockInfo) = .empty,
    statements: List(g.Statement) = .empty,
    origins: List(Origin) = .empty,
    projections: List(g.Projection) = .empty,
    targets: List(g.Target) = .empty,
    locals: List(g.LocalInfo) = .empty,
    operands: List(g.Operand) = .empty,
    origin: Origin,

    fn field(s: *Machine, i: usize, t: T) !g.Place {
        const start = try index(s.projections.items.len);
        try s.projections.appendSlice(s.a, s.path);
        try s.projections.append(s.a, .{ .field = .{ .index = try index(i), .ty = t } });
        return .{ .local = frame, .path = .{ .start = start, .len = @intCast(s.path.len + 1) } };
    }

    fn place(s: *Machine, p: g.Place) !g.Place {
        const home = s.homes[@backingInt(p.local)];
        const root: g.Place = switch (home) {
            .frame => |slot| slot,
            .local => |l| .of(l),
        };
        if (p.path.len == 0) return root;
        const steps = s.b.projection(p);
        // An index has to be a local, not a field of the frame.
        for (steps) |step| {
            if (step == .index) switch (s.homes[@backingInt(step.index)]) {
                .local => {},
                .frame => |slot| try s.write(.of(s.indices[@backingInt(step.index)]), .{ .copy = slot }, s.origin),
            };
        }
        const start = try index(s.projections.items.len);
        const n = try math.add(u32, p.path.len, root.path.len);
        try s.projections.ensureUnusedCapacity(s.a, n);
        s.projections.appendSliceAssumeCapacity(s.projections.items[root.path.start..][0..root.path.len]);
        for (steps) |step| {
            s.projections.appendAssumeCapacity(if (step != .index)
                step
            else
                .{ .index = switch (s.homes[@backingInt(step.index)]) {
                    .local => |l| l,
                    .frame => s.indices[@backingInt(step.index)],
                } });
        }
        return .{ .local = root.local, .path = .{ .start = start, .len = n } };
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
        for (s.b.operands[r.start..][0..r.len], r.start..) |op, i| s.operands.items[i] = try s.operand(op);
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
            .assign => |x| try s.emit(
                .{ .assign = .{ .place = try s.place(x.place), .value = try s.value(x.value) } },
                o,
            ),
            .set_discriminant => |x| try s.emit(
                .{ .set_discriminant = .{ .place = try s.place(x.place), .variant = x.variant } },
                o,
            ),
            .assume => |op| try s.emit(.{ .assume = try s.operand(op) }, o),
            .copy_nonoverlapping => |x| try s.emit(
                .{ .copy_nonoverlapping = .{
                    .from = try s.operand(x.from),
                    .to = try s.operand(x.to),
                    .count = try s.operand(x.count),
                } },
                o,
            ),
            // The frame owns storage across suspensions. Drop flags already
            // encode the initialization changes at each storage boundary.
            inline .storage_live, .storage_dead => |l, tag| switch (s.homes[@backingInt(l)]) {
                .frame => {},
                .local => |to| try s.emit(@unionInit(g.Statement, @tagName(tag), to), o),
            },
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
        try s.write(s.state, try s.number(s.state_ty, n), o);
    }

    /// Leaves a resumption with one variant of its answer.
    fn give(s: *Machine, v: Variant, value_: ?g.Operand, o: Origin) !void {
        const answer = s.answer orelse return error.SuspendingCancellation;
        const at = try index(s.operands.items.len);
        if (value_) |x| try s.operands.append(s.a, x);
        const kind: g.Aggregate = .{ .adt = .{
            .def = v.def,
            .variant = v.index,
            .args = s.ts.get(answer.ty).adt.args,
        } };
        try s.emit(
            .{ .assign = .{
                .place = .of(.ret),
                .value = .{ .aggregate = .{
                    .kind = kind,
                    .fields = .{ .start = at, .len = @intFromBool(value_ != null) },
                } },
            } },
            o,
        );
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
                if (s.answer) |answer| {
                    const value_: ?g.Operand = if (answer.carries.returned)
                        try s.operand(.{ .move = .of(.ret) })
                    else
                        null;
                    try s.give(answer.returns, value_, o);
                }
                try s.set(1, o);
                return .return_;
            },
            .yield => |x| {
                // The function that ends the coroutine never gets here.
                const answer = s.answer orelse return .unreachable_;
                try s.give(answer.yields, if (answer.carries.yielded) try s.operand(x.value) else null, o);
                try s.set(suspension, o);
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
                    .overflow, .overflow_neg, .div_by_zero, .rem_by_zero, .null_pointer, .resumed => {},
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
        try s.blocks.append(s.a, .{
            .statements = .{ .start = start, .len = (try index(s.statements.items.len)) - start },
            .origin = o,
            .terminator = t,
            .cleanup = cleanup,
        });
        return @fromBackingInt(id);
    }

    fn target(s: *Machine, n: u32, b: g.Block) !void {
        try s.targets.append(s.a, .{ .value = n, .block = b });
    }

    /// The function that ends the coroutine: by its state. One that never ran still has its captures.
    fn cancel(s: *Machine, owned: bool) !void {
        const o = s.b.blocks[0].origin;
        const base = try index(s.targets.items.len);
        var start = try index(s.statements.items.len);
        try s.set(1, o);
        const done = try s.finish(start, .return_, o, false);
        const unstarted = if (!owned) done else blk: {
            start = try index(s.statements.items.len);
            try s.set(2, o);
            break :blk try s.finish(
                start,
                .{ .drop = .{ .place = s.homes[captured].frame, .target = done, .unwind = .resume_ } },
                o,
                false,
            );
        };
        for (0..fixed) |n| try s.target(try index(n), if (n == 0) unstarted else done);
        for (s.b.blocks) |block| {
            if (block.terminator != .yield) continue;
            const n = (try index(s.targets.items.len)) - base;
            if (block.terminator.yield.on_drop) |to| {
                start = try index(s.statements.items.len);
                try s.set(2, block.origin);
                try s.target(n, try s.finish(start, .{ .goto = relocated(to) }, block.origin, false));
            } else try s.target(n, done);
        }
        try s.enter(base, o);
    }

    fn dispatch(s: *Machine) !void {
        const o = s.b.blocks[0].origin;
        const base = try index(s.targets.items.len);
        var start = try index(s.statements.items.len);
        // Mark running before executing any user code. Even an implicit
        // unwind out of a call leaves the frame poisoned.
        try s.set(2, o);
        try s.target(0, try s.finish(start, .{ .goto = relocated(.entry) }, o, false));
        start = try index(s.statements.items.len);
        if (s.answer.?.carries.yielded) {
            // An iterator that has ended stays at its end.
            try s.give(s.answer.?.returns, null, o);
            try s.target(1, try s.finish(start, .return_, o, false));
        } else try s.target(1, try s.fail(.{ .resumed = .task_returned }));
        try s.target(2, try s.fail(.{ .resumed = if (s.answer.?.context == null) .gen_panicked else .task_panicked }));
        for (s.b.blocks) |block| {
            if (block.terminator != .yield) continue;
            const y = block.terminator.yield;
            start = try index(s.statements.items.len);
            try s.set(2, block.origin);
            // The context is an argument of each call already.
            if (s.answer.?.context == null) {
                try s.write(
                    try s.place(y.resume_arg),
                    .{ .constant = .{ .ty = .unit, .value = .zero_sized } },
                    block.origin,
                );
            }
            const id = try s.finish(start, .{ .goto = relocated(y.resume_at) }, block.origin, false);
            try s.target((try index(s.targets.items.len)) - base, id);
        }
        try s.enter(base, o);
    }

    fn fail(s: *Machine, message: g.Terminator.Assert) !g.Block {
        const o = s.answer.?.origin;
        const start = try index(s.statements.items.len);
        const trap = try s.finish(start, .unreachable_, o, false);
        return s.finish(
            start,
            .{ .assert = .{
                .cond = try s.number(.bool, 0),
                .expected = true,
                .message = message,
                .target = trap,
                .unwind = .resume_,
            } },
            o,
            false,
        );
    }

    /// The first block goes where the state says.
    fn enter(s: *Machine, base: u32, o: Origin) !void {
        const trap = try s.finish(try index(s.statements.items.len), .unreachable_, o, false);
        const r: g.Range = .{ .start = base, .len = (try index(s.targets.items.len)) - base };
        s.blocks.items[0] = .{
            .origin = o,
            .statements = .{},
            .terminator = .{ .switch_int = .{
                .value = .{ .copy = s.state },
                .ty = s.state_ty,
                .targets = r,
                .otherwise = trap,
            } },
        };
    }
};

fn checkCancellation(a: A, b: *const g.Body) !void {
    const seen = try a.alloc(bool, b.blocks.len);
    @memset(seen, false);
    var work: List(g.Block) = .empty;
    for (b.blocks) |block| {
        if (block.terminator == .yield) {
            if (block.terminator.yield.on_drop) |target| try work.append(a, target);
        }
    }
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

/// `b` is the body of the coroutine `self`, its drops in place. `owned`: what it captured owes a drop.
pub fn machine(a: A, ts: ty.Types, b: *const g.Body, self: T, answer: Answer, owned: bool) !Pair {
    if (b.phase != .checked) return error.ExpectedCheckedCoroutine;
    try validate(b);
    try checkCancellation(a, b);
    if (b.spread) return error.GapCoroutineSpread;
    if (b.args != @as(u32, if (answer.context == null) 1 else 2) or b.locals.len <= b.args) {
        return error.InvalidArguments;
    }
    if (b.blocks.len >= math.maxInt(u32) - 4 or b.locals.len >= math.maxInt(u32) - 4) return error.CoroutineTooLarge;
    var states: u32 = fixed;
    for (b.blocks) |block| {
        if (block.terminator == .yield) {
            const y = block.terminator.yield;
            states += 1;
            if (answer.context) |context| {
                if (y.resume_arg.path.len != 0 or
                    @backingInt(y.resume_arg.local) != b.args or
                    b.locals[b.args].ty != context)
                {
                    return error.InconsistentSuspensionType;
                }
            } else if (try g.placeType(ts, b.locals, b.projections, y.resume_arg) != T.unit) {
                return error.GapCoroutineResumeDrop;
            }
        }
    }
    var kept = try @import("../held.zig").across(a, b);
    kept.set(captured);
    // A borrow of the context itself would outlive the call that passed it.
    if (answer.context != null and kept.isSet(b.args)) return error.GapCoroutineContext;
    var fields: List(ty.Arg) = .empty;
    try fields.appendSlice(a, &.{ .of(.ty, stateType(states)), .of(.ty, b.locals[captured].ty) });
    for (b.locals, 0..) |info, i| if (i != captured and kept.isSet(i)) try fields.append(a, .of(.ty, info.ty));
    const shape: g.Frame = .{ .fields = try ts.list(fields.items), .states = states, .entry = .resume_ };
    return .{
        .resume_body = try lower(a, ts, b, self, answer, shape, &kept, owned),
        .drop_body = try lower(
            a,
            ts,
            b,
            self,
            null,
            .{ .fields = shape.fields, .states = states, .entry = .drop },
            &kept,
            owned,
        ),
    };
}

fn lower(
    a: A,
    ts: ty.Types,
    b: *const g.Body,
    self: T,
    answer: ?Answer,
    shape: g.Frame,
    kept: *const std.DynamicBitSetUnmanaged,
    owned: bool,
) !g.Body {
    const o = b.blocks[0].origin;
    const homes = try a.alloc(Home, b.locals.len);
    const indices = try a.alloc(g.Local, b.locals.len);
    var s = Machine{
        .a = a,
        .ts = ts,
        .b = b,
        .homes = homes,
        .state = undefined,
        .state_ty = stateType(shape.states),
        .path = if (answer) |x| x.path else &.{.deref},
        .indices = indices,
        .answer = answer,
        .origin = o,
    };
    try s.operands.appendSlice(a, b.operands);
    s.state = try s.field(0, s.state_ty);
    try s.locals.append(a, .{ .ty = if (answer) |x| x.ty else .unit, .mutable = true, .origin = o });
    const by = if (answer) |x|
        x.receiver
    else
        try ts.make(.{ .ref = .{ .region = .re_erased, .mutability = .mut, .ty = self } });
    try s.locals.append(a, .{ .ty = by, .mutable = false, .origin = o });
    const context: usize = if (b.args == 2) b.args else 0;
    if (answer != null and context != 0) {
        try s.locals.append(a, .{ .ty = b.locals[context].ty, .mutable = false, .origin = o });
    }
    const args: u32 = @intCast(s.locals.items.len - 1);
    @memset(indices, .ret);
    for (b.projections) |step| {
        if (step == .index) {
            const l = @backingInt(step.index);
            if (!kept.isSet(l) or indices[l] != .ret) continue;
            indices[l] = @fromBackingInt(try index(s.locals.items.len));
            try s.locals.append(a, .{ .ty = .usize, .mutable = true, .origin = o });
        }
    }
    var owing: u32 = math.maxInt(u32);
    var next: usize = 2;
    for (b.locals, homes, 0..) |info, *home, i| {
        if (i == b.owing) owing = try index(s.locals.items.len);
        home.* = if (i == captured) .{ .frame = try s.field(1, info.ty) } else if (kept.isSet(i)) slot: {
            next += 1;
            break :slot .{ .frame = try s.field(next - 1, info.ty) };
        } else if (i == context and i != 0 and answer != null) .{ .local = @fromBackingInt(2) } else own: {
            try s.locals.append(a, info);
            break :own .{ .local = @fromBackingInt(try index(s.locals.items.len - 1)) };
        };
    }
    for (b.targets) |x| try s.targets.append(a, .{ .block = relocated(x.block), .value = x.value });
    _ = try s.blocks.addOne(a);
    var n: u32 = fixed;
    for (b.blocks) |block| {
        const start = try index(s.statements.items.len);
        const r = block.statements;
        for (b.statements[r.start..][0..r.len], b.statement_origins[r.start..][0..r.len]) |st, origin| {
            try s.statement(st, origin);
        }
        const t = try s.term(block.terminator, block.origin, n);
        if (block.terminator == .yield) n += 1;
        _ = try s.finish(start, t, block.origin, block.cleanup);
    }
    if (answer == null) try s.cancel(owned) else try s.dispatch();
    var out = b.*;
    out.phase = .lowered;
    out.frame = shape;
    out.args = args;
    out.locals = s.locals.items;
    out.owing = owing;
    out.blocks = s.blocks.items;
    out.statements = s.statements.items;
    out.statement_origins = s.origins.items;
    out.projections = s.projections.items;
    out.operands = s.operands.items;
    out.targets = s.targets.items;
    try validate(&out);
    return out;
}
