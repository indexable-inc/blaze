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
const numbers = @import("../../types/numbers.zig");
const layout = @import("../../layout/mod.zig");
const Order = @import("../order.zig").Order;
const Work = @import("../order.zig").Work;
const Next = @import("../order.zig").Next;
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

    pub fn place(s: *Machine, p: g.Place) !g.Place {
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

    /// Where they are used: to read one can take a statement of its own.
    fn all(s: *Machine, r: g.Range) !void {
        for (s.b.operands[r.start..][0..r.len], r.start..) |op, i| s.operands.items[i] = try op.at(s);
    }

    fn value(s: *Machine, v: g.Rvalue) !g.Rvalue {
        var out = v;
        switch (out) {
            .use => |*x| x.* = try x.at(s),
            inline .repeat, .cast, .unary => |*x| x.value = try x.value.at(s),
            inline .ref, .raw_ref => |*x| x.place = try s.place(x.place),
            inline .binary, .checked, .unchecked => |*x| {
                x.lhs = try x.lhs.at(s);
                x.rhs = try x.rhs.at(s);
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
            .assume => |op| try s.emit(.{ .assume = try op.at(s) }, o),
            .copy_nonoverlapping => |x| try s.emit(
                .{ .copy_nonoverlapping = .{
                    .from = try x.from.at(s),
                    .to = try x.to.at(s),
                    .count = try x.count.at(s),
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
        const k = try numbers.integerTerm(s.ts, t, n);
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
                x.value = try x.value.at(s);
                if (x.otherwise) |to| x.otherwise = relocated(to);
            },
            .return_, .canceled => {
                if (s.answer) |answer| {
                    const value_: ?g.Operand = if (answer.carries.returned)
                        try g.Operand.at(.{ .move = .of(.ret) }, s)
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
                try s.give(answer.yields, if (answer.carries.yielded) try x.value.at(s) else null, o);
                try s.set(suspension, o);
                return .return_;
            },
            .drop => |*x| {
                x.place = try s.place(x.place);
                x.target = relocated(x.target);
                relocateUnwind(&x.unwind);
            },
            .call => |*x| {
                x.callee = try x.callee.at(s);
                try s.all(x.args);
                x.dest = try s.place(x.dest);
                if (x.target) |to| x.target = relocated(to);
                relocateUnwind(&x.unwind);
            },
            .assert => |*x| {
                x.cond = try x.cond.at(s);
                x.target = relocated(x.target);
                relocateUnwind(&x.unwind);
                switch (x.message) {
                    .bounds => |*m| {
                        m.len = try m.len.at(s);
                        m.index = try m.index.at(s);
                    },
                    .misaligned => |*m| {
                        m.required = try m.required.at(s);
                        m.found = try m.found.at(s);
                    },
                    .invalid_enum => |*m| m.* = try m.at(s),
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
    const conflict_matrix = try frameConflicts(a, b, &kept);
    const shape: g.Frame = .{
        .fields = try ts.list(fields.items),
        .states = states,
        .entry = .resume_,
        .conflicts = conflict_matrix,
    };
    return .{
        .resume_body = try lower(a, ts, b, self, answer, shape, &kept, owned),
        .drop_body = try lower(
            a,
            ts,
            b,
            self,
            null,
            .{ .fields = shape.fields, .states = states, .entry = .drop, .conflicts = conflict_matrix },
            &kept,
            owned,
        ),
    };
}

/// Computes the packed upper-triangular conflict matrix over saved coroutine locals (`fields[2..]`).
/// Returns empty when fewer than two locals are tracked, work exceeds the bound, or every pair conflicts.
fn frameConflicts(a: A, b: *const g.Body, kept: *const std.DynamicBitSetUnmanaged) ![]const u8 {
    const none = math.maxInt(u32);
    const local_to_saved = try a.alloc(u32, b.locals.len);
    @memset(local_to_saved, none);
    var saved_total: usize = 0;
    for (0..b.locals.len) |i| {
        if (i == captured or !kept.isSet(i)) continue;
        std.debug.assert(i == 0 or i > b.args);
        if (saved_total < layout.max_overlap_locals) local_to_saved[i] = @intCast(saved_total);
        saved_total += 1;
    }
    const tracked = @min(saved_total, @as(usize, layout.max_overlap_locals));
    if (tracked < 2) return &.{};
    const words = (tracked + 63) / 64;
    if (words > (1 << 19) / @max(b.blocks.len, 1)) return &.{};

    var analyzer = try ConflictAnalyzer.init(a, b, local_to_saved, tracked, words);
    try analyzer.solveForward();
    try analyzer.solveBackward();
    return analyzer.collect();
}

const ConflictAnalyzer = struct {
    const none = math.maxInt(u32);
    const Facts = struct { held: u64 = 0, loaned: u64 = 0, raw: u64 = 0 };
    const LogEntry = struct { word: u32, old: Facts };

    a: A,
    b: *const g.Body,
    order: Order,
    local_to_saved: []const u32,
    tracked: usize,
    words: usize,
    before: []Facts,
    live_in: []u64,

    fn init(a: A, b: *const g.Body, local_to_saved: []const u32, tracked: usize, words: usize) !ConflictAnalyzer {
        const total = b.blocks.len * words;
        const before = try a.alloc(Facts, total);
        @memset(before, .{});
        const live_in = try a.alloc(u64, total);
        @memset(live_in, 0);
        return .{
            .a = a,
            .b = b,
            .order = try .init(a, b),
            .local_to_saved = local_to_saved,
            .tracked = tracked,
            .words = words,
            .before = before,
            .live_in = live_in,
        };
    }

    fn savedOf(s: *const ConflictAnalyzer, local: g.Local) ?u32 {
        const idx = s.local_to_saved[@backingInt(local)];
        return if (idx == none) null else idx;
    }

    fn leaves(s: *const ConflictAnalyzer, p: g.Place) bool {
        for (s.b.projection(p)) |step| if (step == .deref) return true;
        return false;
    }

    fn rowFacts(s: *ConflictAnalyzer, block: usize) []Facts {
        return s.before[block * s.words ..][0..s.words];
    }

    fn rowLive(s: *ConflictAnalyzer, block: usize) []u64 {
        return s.live_in[block * s.words ..][0..s.words];
    }

    fn mutate(log: ?*List(LogEntry), a: A, row: []Facts, word: usize) !*Facts {
        if (log) |entries| try entries.append(a, .{ .word = @intCast(word), .old = row[word] });
        return &row[word];
    }

    fn forwardPlace(s: *const ConflictAnalyzer, row: []Facts, log: ?*List(LogEntry), p: g.Place, kind: enum {
        write,
        borrow,
        raw,
        consume,
    }) !void {
        const idx = s.savedOf(p.local) orelse return;
        if (s.leaves(p)) return;
        const bit = @as(u64, 1) << @intCast(idx & 63);
        const slot = try mutate(log, s.a, row, idx >> 6);
        switch (kind) {
            .write => slot.held |= bit,
            .borrow => slot.loaned |= bit,
            .raw => slot.raw |= bit,
            .consume => if (p.path.len == 0) {
                slot.held &= ~bit;
                slot.loaned &= ~bit;
            },
        }
    }

    fn forwardOperand(s: *const ConflictAnalyzer, row: []Facts, log: ?*List(LogEntry), op: g.Operand) !void {
        if (op == .move) try s.forwardPlace(row, log, op.move, .consume);
    }

    fn forwardValue(s: *const ConflictAnalyzer, row: []Facts, log: ?*List(LogEntry), v: g.Rvalue) !void {
        switch (v) {
            .use => |op| try s.forwardOperand(row, log, op),
            inline .repeat, .cast, .unary => |x| try s.forwardOperand(row, log, x.value),
            inline .binary, .checked, .unchecked => |x| {
                try s.forwardOperand(row, log, x.lhs);
                try s.forwardOperand(row, log, x.rhs);
            },
            .aggregate => |x| for (s.b.operands[x.fields.start..][0..x.fields.len]) |op| {
                try s.forwardOperand(row, log, op);
            },
            .ref => |x| if (x.kind != .fake) try s.forwardPlace(row, log, x.place, .borrow),
            .raw_ref => |x| try s.forwardPlace(row, log, x.place, .raw),
            .discriminant, .thread_local, .size_of, .align_of, .runtime_check => {},
        }
    }

    fn forwardStmt(s: *const ConflictAnalyzer, row: []Facts, log: ?*List(LogEntry), st: g.Statement) !void {
        switch (st) {
            .assign => |x| {
                try s.forwardValue(row, log, x.value);
                try s.forwardPlace(row, log, x.place, .write);
            },
            .set_discriminant => |x| try s.forwardPlace(row, log, x.place, .write),
            .storage_live, .storage_dead => |l| if (s.savedOf(l)) |idx| {
                const bit = @as(u64, 1) << @intCast(idx & 63);
                const slot = try mutate(log, s.a, row, idx >> 6);
                slot.held &= ~bit;
                slot.loaned &= ~bit;
                slot.raw &= ~bit;
            },
            .assume => |op| try s.forwardOperand(row, log, op),
            .copy_nonoverlapping => |x| {
                try s.forwardOperand(row, log, x.from);
                try s.forwardOperand(row, log, x.to);
                try s.forwardOperand(row, log, x.count);
            },
            .fake_read, .ascribe, .mention => {},
        }
    }

    fn forwardTerm(s: *const ConflictAnalyzer, row: []Facts, t: g.Terminator) !void {
        switch (t) {
            .call => |x| {
                try s.forwardOperand(row, null, x.callee);
                for (s.b.operands[x.args.start..][0..x.args.len]) |op| try s.forwardOperand(row, null, op);
            },
            .yield => |y| try s.forwardOperand(row, null, y.value),
            .switch_int => |x| try s.forwardOperand(row, null, x.value),
            .drop => |x| {
                if (x.with) |w| if (w == .call) try s.forwardPlace(row, null, w.call.context, .raw);
                try s.forwardPlace(row, null, x.place, .consume);
            },
            .assert => |x| {
                try s.forwardOperand(row, null, x.cond);
                switch (x.message) {
                    .bounds => |m| {
                        try s.forwardOperand(row, null, m.len);
                        try s.forwardOperand(row, null, m.index);
                    },
                    .misaligned => |m| {
                        try s.forwardOperand(row, null, m.required);
                        try s.forwardOperand(row, null, m.found);
                    },
                    .invalid_enum => |op| try s.forwardOperand(row, null, op),
                    .overflow, .overflow_neg, .div_by_zero, .rem_by_zero, .null_pointer, .resumed => {},
                }
            },
            else => {},
        }
    }

    fn solveForward(s: *ConflictAnalyzer) !void {
        const n = s.order.blocks.len;
        const seen = try s.a.alloc(bool, n);
        @memset(seen, false);
        seen[0] = true;
        const cur = try s.a.alloc(Facts, s.words);
        var work: Work = try .init(s.a, n, .forward);
        work.put(0);
        while (work.pop()) |at| {
            const id = s.order.blocks[at];
            const i = @backingInt(id);
            @memcpy(cur, s.rowFacts(i));
            const r = s.b.blocks[i].statements;
            for (s.b.statements[r.start..][0..r.len]) |st| try s.forwardStmt(cur, null, st);
            const term = s.b.blocks[i].terminator;
            try s.forwardTerm(cur, term);
            var next: Next = .of(s.b, id);
            while (next.next()) |to| {
                const j = s.order.at[@backingInt(to)];
                const dst = s.rowFacts(@backingInt(to));
                var changed = false;
                for (dst, cur) |*d, c| {
                    const merged: Facts = .{
                        .held = d.held | c.held,
                        .loaned = d.loaned | c.loaned,
                        .raw = d.raw | c.raw,
                    };
                    if (!std.meta.eql(merged, d.*)) {
                        d.* = merged;
                        changed = true;
                    }
                }
                const edge_write: ?g.Place = switch (term) {
                    .call => |x| if (x.target == to) x.dest else null,
                    .yield => |y| if (y.resume_at == to) y.resume_arg else null,
                    else => null,
                };
                if (edge_write) |p| {
                    if (!s.leaves(p)) {
                        if (s.savedOf(p.local)) |idx| {
                            const bit = @as(u64, 1) << @intCast(idx & 63);
                            if (dst[idx >> 6].held & bit == 0) {
                                dst[idx >> 6].held |= bit;
                                changed = true;
                            }
                        }
                    }
                }
                if (changed or !seen[j]) work.put(j);
                seen[j] = true;
            }
        }
    }

    fn setBit(row: []u64, idx: u32) void {
        row[idx >> 6] |= @as(u64, 1) << @intCast(idx & 63);
    }

    fn clearBit(row: []u64, idx: u32) void {
        row[idx >> 6] &= ~(@as(u64, 1) << @intCast(idx & 63));
    }

    fn addPlaceRead(s: *const ConflictAnalyzer, live: []u64, p: g.Place, is_write: bool) void {
        if (!is_write or s.leaves(p)) {
            if (s.savedOf(p.local)) |idx| setBit(live, idx);
        }
        for (s.b.projection(p)) |step| {
            if (step == .index) if (s.savedOf(step.index)) |idx| setBit(live, idx);
        }
    }

    fn addOperandRead(s: *const ConflictAnalyzer, live: []u64, op: g.Operand) void {
        switch (op) {
            .copy => |p| s.addPlaceRead(live, p, false),
            .move => |p| s.addPlaceRead(live, p, false),
            .constant => {},
        }
    }

    fn addValueReads(s: *const ConflictAnalyzer, live: []u64, v: g.Rvalue) void {
        switch (v) {
            .use => |op| s.addOperandRead(live, op),
            inline .repeat, .cast, .unary => |x| s.addOperandRead(live, x.value),
            inline .binary, .checked, .unchecked => |x| {
                s.addOperandRead(live, x.lhs);
                s.addOperandRead(live, x.rhs);
            },
            .aggregate => |x| for (s.b.operands[x.fields.start..][0..x.fields.len]) |op| s.addOperandRead(live, op),
            .ref => |x| if (x.kind != .fake) s.addPlaceRead(live, x.place, false),
            .raw_ref => |x| s.addPlaceRead(live, x.place, false),
            .discriminant => |p| s.addPlaceRead(live, p, false),
            .thread_local, .size_of, .align_of, .runtime_check => {},
        }
    }

    fn unionLive(dst: []u64, src: []const u64) void {
        for (dst, src) |*d, x| d.* |= x;
    }

    fn liveBeforeTerm(s: *ConflictAnalyzer, id: g.Block, out: []u64) void {
        @memset(out, 0);
        const term = s.b.blocks[@backingInt(id)].terminator;
        switch (term) {
            .call => |x| {
                if (x.target) |to| {
                    unionLive(out, s.rowLive(@backingInt(to)));
                    if (x.dest.path.len == 0) if (s.savedOf(x.dest.local)) |idx| clearBit(out, idx);
                }
                if (x.unwind == .cleanup) unionLive(out, s.rowLive(@backingInt(x.unwind.cleanup)));
                s.addPlaceRead(out, x.dest, true);
                s.addOperandRead(out, x.callee);
                for (s.b.operands[x.args.start..][0..x.args.len]) |op| s.addOperandRead(out, op);
            },
            .yield => |y| {
                unionLive(out, s.rowLive(@backingInt(y.resume_at)));
                if (y.resume_arg.path.len == 0) if (s.savedOf(y.resume_arg.local)) |idx| clearBit(out, idx);
                if (y.on_drop) |to| unionLive(out, s.rowLive(@backingInt(to)));
                s.addPlaceRead(out, y.resume_arg, true);
                s.addOperandRead(out, y.value);
            },
            .return_ => if (s.savedOf(.ret)) |idx| setBit(out, idx),
            .drop => |x| {
                unionLive(out, s.rowLive(@backingInt(x.target)));
                if (x.unwind == .cleanup) unionLive(out, s.rowLive(@backingInt(x.unwind.cleanup)));
                s.addPlaceRead(out, x.place, false);
                if (x.with) |w| if (w == .call) s.addPlaceRead(out, w.call.context, false);
            },
            .switch_int => |x| {
                var next: Next = .of(s.b, id);
                while (next.next()) |to| unionLive(out, s.rowLive(@backingInt(to)));
                s.addOperandRead(out, x.value);
            },
            .assert => |x| {
                unionLive(out, s.rowLive(@backingInt(x.target)));
                if (x.unwind == .cleanup) unionLive(out, s.rowLive(@backingInt(x.unwind.cleanup)));
                s.addOperandRead(out, x.cond);
                switch (x.message) {
                    .bounds => |m| {
                        s.addOperandRead(out, m.len);
                        s.addOperandRead(out, m.index);
                    },
                    .misaligned => |m| {
                        s.addOperandRead(out, m.required);
                        s.addOperandRead(out, m.found);
                    },
                    .invalid_enum => |op| s.addOperandRead(out, op),
                    .overflow, .overflow_neg, .div_by_zero, .rem_by_zero, .null_pointer, .resumed => {},
                }
            },
            .goto => |to| unionLive(out, s.rowLive(@backingInt(to))),
            .canceled, .unwind_resume, .unwind_terminate, .unreachable_ => {},
            .tail_call, .false_edge, .false_unwind => unreachable,
        }
    }

    fn backwardStmt(s: *const ConflictAnalyzer, live: []u64, st: g.Statement) void {
        switch (st) {
            .assign => |x| {
                if (x.place.path.len == 0) if (s.savedOf(x.place.local)) |idx| clearBit(live, idx);
                s.addPlaceRead(live, x.place, true);
                s.addValueReads(live, x.value);
            },
            .storage_live, .storage_dead => |l| if (s.savedOf(l)) |idx| clearBit(live, idx),
            .set_discriminant => |x| s.addPlaceRead(live, x.place, true),
            .assume => |op| s.addOperandRead(live, op),
            .copy_nonoverlapping => |x| {
                s.addOperandRead(live, x.from);
                s.addOperandRead(live, x.to);
                s.addOperandRead(live, x.count);
            },
            .fake_read, .ascribe, .mention => {},
        }
    }

    fn solveBackward(s: *ConflictAnalyzer) !void {
        const n = s.order.blocks.len;
        const cur = try s.a.alloc(u64, s.words);
        var work: Work = try .init(s.a, n, .backward);
        for (0..n) |at| work.put(at);
        while (work.pop()) |at| {
            const id = s.order.blocks[at];
            const i = @backingInt(id);
            s.liveBeforeTerm(id, cur);
            const r = s.b.blocks[i].statements;
            var k = r.len;
            while (k != 0) {
                k -= 1;
                s.backwardStmt(cur, s.b.statements[r.start + k]);
            }
            const dst = s.rowLive(i);
            var new_bits: u64 = 0;
            for (dst, cur) |*d, c| {
                new_bits |= c & ~d.*;
                d.* |= c;
            }
            if (new_bits != 0) for (s.order.before(at)) |from| work.put(from);
        }
    }

    fn addEdge(matrix: []u8, u: u32, v: u32) void {
        if (u == v) return;
        const pos = layout.conflictBit(u, v);
        matrix[pos.byte] |= pos.mask;
    }

    fn addMask(matrix: []u8, u: u32, mask: []const u64) void {
        for (mask, 0..) |word_bits, w| {
            var bits = word_bits;
            while (bits != 0) : (bits &= bits - 1) {
                const v: u32 = @intCast(w * 64 + @ctz(bits));
                addEdge(matrix, u, v);
            }
        }
    }

    fn addClique(matrix: []u8, mask: []const u64) void {
        for (mask, 0..) |word_bits, w| {
            var bits = word_bits;
            while (bits != 0) : (bits &= bits - 1) {
                const u: u32 = @intCast(w * 64 + @ctz(bits));
                addMask(matrix, u, mask);
            }
        }
    }

    fn computeOccupied(out: []u64, facts: []const Facts, live: []const u64) void {
        for (out, facts, live) |*o, f, l| o.* = (f.held & l) | f.loaned | f.raw;
    }

    fn collectTermConflicts(
        s: *ConflictAnalyzer,
        matrix: []u8,
        id: g.Block,
        facts: []const Facts,
        scratch_facts: []Facts,
        scratch_live: []u64,
        scratch_occ: []u64,
        reads_buf: []u64,
    ) !void {
        const term = s.b.blocks[@backingInt(id)].terminator;
        switch (term) {
            .yield => |y| {
                @memcpy(scratch_facts, facts);
                try s.forwardOperand(scratch_facts, null, y.value);
                @memcpy(scratch_live, s.rowLive(@backingInt(y.resume_at)));
                if (y.resume_arg.path.len == 0) if (s.savedOf(y.resume_arg.local)) |idx| clearBit(scratch_live, idx);
                if (y.on_drop) |to| unionLive(scratch_live, s.rowLive(@backingInt(to)));
                computeOccupied(scratch_occ, scratch_facts, scratch_live);
                addClique(matrix, scratch_occ);
                if (!s.leaves(y.resume_arg)) {
                    if (s.savedOf(y.resume_arg.local)) |w| {
                        addMask(matrix, w, scratch_occ);
                        @memset(reads_buf, 0);
                        s.addOperandRead(reads_buf, y.value);
                        s.addPlaceRead(reads_buf, y.resume_arg, true);
                        addMask(matrix, w, reads_buf);
                        scratch_facts[w >> 6].held |= @as(u64, 1) << @intCast(w & 63);
                        computeOccupied(scratch_occ, scratch_facts, s.rowLive(@backingInt(y.resume_at)));
                        addMask(matrix, w, scratch_occ);
                    }
                }
            },
            .call => |x| {
                if (s.leaves(x.dest)) return;
                const w = s.savedOf(x.dest.local) orelse return;
                @memcpy(scratch_facts, facts);
                try s.forwardOperand(scratch_facts, null, x.callee);
                for (s.b.operands[x.args.start..][0..x.args.len]) |op| try s.forwardOperand(scratch_facts, null, op);
                @memset(reads_buf, 0);
                s.addOperandRead(reads_buf, x.callee);
                for (s.b.operands[x.args.start..][0..x.args.len]) |op| s.addOperandRead(reads_buf, op);
                s.addPlaceRead(reads_buf, x.dest, true);
                addMask(matrix, w, reads_buf);
                for (scratch_occ, scratch_facts) |*o, f| o.* = f.loaned | f.raw;
                addMask(matrix, w, scratch_occ);
                if (x.unwind == .cleanup) {
                    computeOccupied(scratch_occ, scratch_facts, s.rowLive(@backingInt(x.unwind.cleanup)));
                    addMask(matrix, w, scratch_occ);
                }
                if (x.target) |to| {
                    scratch_facts[w >> 6].held |= @as(u64, 1) << @intCast(w & 63);
                    computeOccupied(scratch_occ, scratch_facts, s.rowLive(@backingInt(to)));
                    addMask(matrix, w, scratch_occ);
                }
            },
            .drop => |x| {
                @memcpy(scratch_facts, facts);
                try s.forwardTerm(scratch_facts, term);
                @memcpy(scratch_live, s.rowLive(@backingInt(x.target)));
                if (x.unwind == .cleanup) unionLive(scratch_live, s.rowLive(@backingInt(x.unwind.cleanup)));
                computeOccupied(scratch_occ, scratch_facts, scratch_live);
                @memset(reads_buf, 0);
                s.addPlaceRead(reads_buf, x.place, false);
                if (x.with) |w| if (w == .call) s.addPlaceRead(reads_buf, w.call.context, false);
                if (!s.leaves(x.place)) {
                    if (s.savedOf(x.place.local)) |u| {
                        addMask(matrix, u, scratch_occ);
                        addMask(matrix, u, reads_buf);
                    }
                }
                if (x.with) |w| {
                    if (w == .call and !s.leaves(w.call.context)) {
                        if (s.savedOf(w.call.context.local)) |u| {
                            addMask(matrix, u, scratch_occ);
                            addMask(matrix, u, reads_buf);
                        }
                    }
                }
            },
            else => {},
        }
    }

    fn collectStmtConflicts(
        s: *const ConflictAnalyzer,
        matrix: []u8,
        st: g.Statement,
        occ: []const u64,
        reads_buf: []u64,
    ) void {
        var writes: [2]u32 = undefined;
        var write_len: usize = 0;
        @memset(reads_buf, 0);
        switch (st) {
            .assign => |x| {
                if (!s.leaves(x.place)) {
                    if (s.savedOf(x.place.local)) |w| {
                        writes[write_len] = w;
                        write_len += 1;
                    }
                }
                switch (x.value) {
                    .ref => |r| if (r.kind != .fake and !s.leaves(r.place)) {
                        if (s.savedOf(r.place.local)) |w| {
                            writes[write_len] = w;
                            write_len += 1;
                        }
                    },
                    .raw_ref => |r| if (!s.leaves(r.place)) {
                        if (s.savedOf(r.place.local)) |w| {
                            writes[write_len] = w;
                            write_len += 1;
                        }
                    },
                    else => {},
                }
                if (write_len == 0) return;
                s.addPlaceRead(reads_buf, x.place, true);
                s.addValueReads(reads_buf, x.value);
            },
            .set_discriminant => |x| {
                if (s.leaves(x.place)) return;
                const w = s.savedOf(x.place.local) orelse return;
                writes[0] = w;
                write_len = 1;
                s.addPlaceRead(reads_buf, x.place, true);
            },
            .storage_live, .storage_dead, .assume, .copy_nonoverlapping, .fake_read, .ascribe, .mention => return,
        }
        for (writes[0..write_len]) |w| {
            addMask(matrix, w, occ);
            addMask(matrix, w, reads_buf);
            for (writes[0..write_len]) |w2| addEdge(matrix, w, w2);
        }
    }

    fn collect(s: *ConflictAnalyzer) ![]const u8 {
        const matrix = try s.a.alloc(u8, layout.conflictBytes(s.tracked));
        @memset(matrix, 0);
        const facts = try s.a.alloc(Facts, s.words);
        const scratch_facts = try s.a.alloc(Facts, s.words);
        const live = try s.a.alloc(u64, s.words);
        const scratch_live = try s.a.alloc(u64, s.words);
        const occ = try s.a.alloc(u64, s.words);
        const reads_buf = try s.a.alloc(u64, s.words);
        var log: List(LogEntry) = .empty;
        var marks: List(u32) = .empty;

        for (s.order.blocks) |id| {
            const i = @backingInt(id);
            @memcpy(facts, s.rowFacts(i));
            log.clearRetainingCapacity();
            marks.clearRetainingCapacity();
            const r = s.b.blocks[i].statements;
            for (s.b.statements[r.start..][0..r.len]) |st| {
                try marks.append(s.a, @intCast(log.items.len));
                try s.forwardStmt(facts, &log, st);
            }
            try s.collectTermConflicts(matrix, id, facts, scratch_facts, scratch_live, occ, reads_buf);
            s.liveBeforeTerm(id, live);
            var k = r.len;
            while (k != 0) {
                k -= 1;
                const st = s.b.statements[r.start + k];
                computeOccupied(occ, facts, live);
                s.collectStmtConflicts(matrix, st, occ, reads_buf);
                s.backwardStmt(live, st);
                const mark = marks.pop().?;
                while (log.items.len > mark) {
                    const entry = log.pop().?;
                    facts[entry.word] = entry.old;
                }
            }
        }
        const total_pairs = s.tracked * (s.tracked - 1) / 2;
        var set_bits: usize = 0;
        for (matrix) |byte| set_bits += @popCount(byte);
        std.debug.assert(set_bits <= total_pairs);
        return if (set_bits == total_pairs) &.{} else matrix;
    }
};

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
