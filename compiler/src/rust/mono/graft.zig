//! Puts the graph of one instance into that of another, where a call or a drop stood. A coroutine's functions work on
//! its frame through a pointer. Put in place, each field of the frame becomes a local of the host, so nothing has an
//! address that the program does not take itself.
const std = @import("std");
const g = @import("../flow/graph.zig");
const ty = @import("../types/ty.zig");
const A = std.mem.Allocator;
const List = std.ArrayList;
const T = ty.Ty;

/// How a statement or a terminator touches a place.
pub const How = enum { write, set, copy, move, borrow, tag, drop, result, live, dead, index };

/// Tells `sink.at(place, how)` each place that `node`, a statement or a terminator, touches.
pub fn visit(b: *const g.Body, node: anytype, sink: anytype) !void {
    const v: Visit(@TypeOf(sink)) = .{ .b = b, .sink = sink };
    if (@TypeOf(node) == g.Statement) try v.statement(node) else try v.terminator(node);
}

/// The same for what an assignment reads.
pub fn reads(b: *const g.Body, value: g.Rvalue, sink: anytype) !void {
    const v: Visit(@TypeOf(sink)) = .{ .b = b, .sink = sink };
    try v.rvalue(value);
}

fn Visit(comptime Sink: type) type {
    return struct {
        b: *const g.Body,
        sink: Sink,

        fn place(v: @This(), p: g.Place, how: How) !void {
            try v.sink.at(p, how);
            for (v.b.projection(p)) |step| if (step == .index) try v.sink.at(.of(step.index), .index);
        }

        fn operand(v: @This(), op: g.Operand) !void {
            switch (op) {
                .copy => |p| try v.place(p, .copy),
                .move => |p| try v.place(p, .move),
                .constant => {},
            }
        }

        fn list(v: @This(), r: g.Range) !void {
            for (v.b.operands[r.start..][0..r.len]) |op| try v.operand(op);
        }

        fn rvalue(v: @This(), value: g.Rvalue) !void {
            switch (value) {
                .use => |op| try v.operand(op),
                inline .repeat, .cast, .unary => |x| try v.operand(x.value),
                inline .ref, .raw_ref => |x| try v.place(x.place, .borrow),
                inline .binary, .checked, .unchecked => |x| {
                    try v.operand(x.lhs);
                    try v.operand(x.rhs);
                },
                .discriminant => |p| try v.place(p, .tag),
                .aggregate => |x| try v.list(x.fields),
                .thread_local, .size_of, .align_of, .runtime_check => {},
            }
        }

        fn statement(v: @This(), st: g.Statement) !void {
            switch (st) {
                .assign => |x| {
                    try v.rvalue(x.value);
                    try v.place(x.place, .write);
                },
                .set_discriminant => |x| try v.place(x.place, .set),
                .storage_live => |l| try v.sink.at(.of(l), .live),
                .storage_dead => |l| try v.sink.at(.of(l), .dead),
                .assume => |op| try v.operand(op),
                .copy_nonoverlapping => |x| {
                    try v.operand(x.from);
                    try v.operand(x.to);
                    try v.operand(x.count);
                },
                .fake_read, .ascribe, .mention => return error.BorrowStatementAfterLowering,
            }
        }

        fn terminator(v: @This(), t: g.Terminator) !void {
            switch (t) {
                .switch_int => |x| try v.operand(x.value),
                .drop => |x| {
                    try v.place(x.place, .drop);
                    if (x.with) |w| if (w == .call) try v.place(w.call.context, .borrow);
                },
                .call => |x| {
                    try v.operand(x.callee);
                    try v.list(x.args);
                    try v.place(x.dest, .result);
                },
                .tail_call => |x| {
                    try v.operand(x.callee);
                    try v.list(x.args);
                },
                .assert => |x| {
                    try v.operand(x.cond);
                    switch (x.message) {
                        .bounds => |m| {
                            try v.operand(m.len);
                            try v.operand(m.index);
                        },
                        .misaligned => |m| {
                            try v.operand(m.required);
                            try v.operand(m.found);
                        },
                        .invalid_enum => |op| try v.operand(op),
                        .overflow, .overflow_neg, .div_by_zero, .rem_by_zero, .null_pointer, .resumed => {},
                    }
                },
                .goto, .return_, .unwind_resume, .unwind_terminate, .unreachable_ => {},
                .yield, .canceled, .false_edge, .false_unwind => return error.InvalidLoweredTerminator,
            }
        }
    };
}

/// The blocks that control goes to from a terminator, each through `each(state, block)`.
pub fn successors(targets: []const g.Target, t: g.Terminator, state: anytype, comptime each: fn (@TypeOf(state), g.Block) A.Error!void) !void {
    switch (t) {
        .goto => |to| try each(state, to),
        .switch_int => |x| {
            for (targets[x.targets.start..][0..x.targets.len]) |to| try each(state, to.block);
            if (x.otherwise) |to| try each(state, to);
        },
        .call => |x| {
            if (x.target) |to| try each(state, to);
            if (x.unwind == .cleanup) try each(state, x.unwind.cleanup);
        },
        inline .drop, .assert => |x| {
            try each(state, x.target);
            if (x.unwind == .cleanup) try each(state, x.unwind.cleanup);
        },
        .return_, .tail_call, .unwind_resume, .unwind_terminate, .unreachable_ => {},
        .yield, .canceled, .false_edge, .false_unwind => return error.InvalidLoweredTerminator,
    }
}

/// `st` with its places from `m.place` and its lists of operands from `m.list`.
pub fn mapStatement(m: anytype, st: g.Statement) !g.Statement {
    return switch (st) {
        .assign => |x| .{ .assign = .{ .value = try mapValue(m, x.value), .place = try m.place(x.place) } },
        .set_discriminant => |x| .{ .set_discriminant = .{ .place = try m.place(x.place), .variant = x.variant } },
        .storage_live => |l| .{ .storage_live = (try m.place(.of(l))).local },
        .storage_dead => |l| .{ .storage_dead = (try m.place(.of(l))).local },
        .assume => |op| .{ .assume = try mapOperand(m, op) },
        .copy_nonoverlapping => |x| .{ .copy_nonoverlapping = .{ .from = try mapOperand(m, x.from), .to = try mapOperand(m, x.to), .count = try mapOperand(m, x.count) } },
        .fake_read, .ascribe, .mention => error.BorrowStatementAfterLowering,
    };
}

pub fn mapOperand(m: anytype, op: g.Operand) !g.Operand {
    return switch (op) {
        .copy => |p| .{ .copy = try m.place(p) },
        .move => |p| .{ .move = try m.place(p) },
        .constant => op,
    };
}

fn mapValue(m: anytype, v: g.Rvalue) !g.Rvalue {
    var out = v;
    switch (out) {
        .use => |*x| x.* = try mapOperand(m, x.*),
        inline .repeat, .cast, .unary => |*x| x.value = try mapOperand(m, x.value),
        inline .ref, .raw_ref => |*x| x.place = try m.place(x.place),
        inline .binary, .checked, .unchecked => |*x| {
            x.lhs = try mapOperand(m, x.lhs);
            x.rhs = try mapOperand(m, x.rhs);
        },
        .discriminant => |*x| x.* = try m.place(x.*),
        .aggregate => |*x| x.fields = try m.list(x.fields),
        .thread_local, .size_of, .align_of, .runtime_check => {},
    }
    return out;
}

/// The same for a terminator, whose blocks come from `m.to`, its targets from `m.targets` and its unwind edges from
/// `m.unwind`.
pub fn mapTerminator(m: anytype, t: g.Terminator) !g.Terminator {
    var out = t;
    switch (out) {
        .goto => |*x| x.* = try m.to(x.*),
        .switch_int => |*x| {
            x.value = try mapOperand(m, x.value);
            x.targets = try m.targets(x.targets);
            if (x.otherwise) |to| x.otherwise = try m.to(to);
        },
        .drop => |*x| {
            // Only a body that is built and not yet checked has one.
            if (x.with != null) return error.InvalidLoweredTerminator;
            x.place = try m.place(x.place);
            x.target = try m.to(x.target);
            x.unwind = try m.unwind(x.unwind);
        },
        .call => |*x| {
            x.callee = try mapOperand(m, x.callee);
            x.args = try m.list(x.args);
            x.dest = try m.place(x.dest);
            if (x.target) |to| x.target = try m.to(to);
            x.unwind = try m.unwind(x.unwind);
        },
        .assert => |*x| {
            x.cond = try mapOperand(m, x.cond);
            x.target = try m.to(x.target);
            x.unwind = try m.unwind(x.unwind);
            switch (x.message) {
                .bounds => |*s| {
                    s.len = try mapOperand(m, s.len);
                    s.index = try mapOperand(m, s.index);
                },
                .misaligned => |*s| {
                    s.required = try mapOperand(m, s.required);
                    s.found = try mapOperand(m, s.found);
                },
                .invalid_enum => |*op| op.* = try mapOperand(m, op.*),
                .overflow, .overflow_neg, .div_by_zero, .rem_by_zero, .null_pointer, .resumed => {},
            }
        },
        .tail_call => return error.InvalidLoweredTerminator,
        .return_, .unwind_resume, .unwind_terminate, .unreachable_ => {},
        .yield, .canceled, .false_edge, .false_unwind => return error.InvalidLoweredTerminator,
    }
    return out;
}

/// For `mapStatement` and `mapTerminator`: other places in the same graph, as `of.at(place)` gives them.
pub fn Change(comptime Of: type) type {
    return struct {
        h: *Host,
        of: Of,

        pub fn place(m: *@This(), p: g.Place) !g.Place {
            return m.of.at(p);
        }

        pub fn list(m: *@This(), r: g.Range) !g.Range {
            const start = try index(m.h.operands.items.len);
            for (r.start..r.start + r.len) |i| {
                const op = try mapOperand(m, m.h.operands.items[i]);
                try m.h.operands.append(m.h.a, op);
            }
            return .{ .start = start, .len = r.len };
        }

        pub fn to(_: *@This(), b: g.Block) !g.Block {
            return b;
        }

        pub fn targets(_: *@This(), r: g.Range) !g.Range {
            return r;
        }

        pub fn unwind(_: *@This(), u: g.Unwind) !g.Unwind {
            return u;
        }
    };
}

/// Where the fields of a coroutine's frame are in the host. See `flow/drops/coroutine.zig`.
pub const Frame = struct {
    state: g.Local,
    /// What the coroutine captured, each on its own.
    captured: []const g.Local,
    /// The locals that a suspension keeps: field 2 and on.
    kept: []const g.Local,
};

const receiver: g.Local = @fromBackingInt(1);

/// Whether the function of a coroutine touches its frame field by field only, so that `Host.put` can take it apart.
pub fn fits(b: *const g.Body) !bool {
    if (b.args != 1 or b.spread or b.asms.len != 0 or b.frame == null or b.session.len != 0) return false;
    const Check = struct {
        b: *const g.Body,
        ok: *bool,
        pub fn at(s: @This(), p: g.Place, how: How) !void {
            if (p.local != receiver) return;
            const steps = s.b.projection(p);
            if (steps.len < 2 or steps[0] != .deref or steps[1] != .field) s.ok.* = false else if (steps[1].field.index == 1) {
                // One that never ran still has what it captured, and all of that ends at once.
                if (if (steps.len == 2) how != .drop else steps[2] != .field) s.ok.* = false;
            }
        }
    };
    var ok = true;
    const check: Check = .{ .b = b, .ok = &ok };
    for (b.blocks) |block| {
        for (b.statements[block.statements.start..][0..block.statements.len]) |st| try visit(b, st, check);
        if (block.terminator == .tail_call or block.terminator == .drop and block.terminator.drop.shell and block.terminator.drop.place.local == receiver) return false;
        try visit(b, block.terminator, check);
    }
    return ok;
}

/// A graph that others are put into.
pub const Host = struct {
    a: A,
    ts: ty.Types,
    /// For the columns that nothing here changes.
    b: g.Body,
    locals: List(g.LocalInfo) = .empty,
    blocks: List(g.BlockInfo) = .empty,
    statements: List(g.Statement) = .empty,
    operands: List(g.Operand) = .empty,
    projections: List(g.Projection) = .empty,
    targets: List(g.Target) = .empty,

    const columns = .{ "locals", "blocks", "statements", "operands", "projections", "targets" };

    pub fn of(a: A, ts: ty.Types, b: g.Body) !Host {
        if (b.statement_origins.len != 0) return error.LocatedInstance;
        var h: Host = .{ .a = a, .ts = ts, .b = b };
        inline for (columns) |name| try @field(h, name).appendSlice(a, @field(b, name));
        return h;
    }

    pub fn view(h: *const Host) g.Body {
        var out = h.b;
        inline for (columns) |name| @field(out, name) = @field(h, name).items;
        return out;
    }

    pub fn list(h: *const Host, r: g.Range) []const g.Statement {
        return h.statements.items[r.start..][0..r.len];
    }

    pub fn local(h: *Host, t: T, origin: @FieldType(g.LocalInfo, "origin")) !g.Local {
        const id: g.Local = @fromBackingInt(try index(h.locals.items.len));
        try h.locals.append(h.a, .{ .ty = t, .mutable = true, .origin = origin });
        return id;
    }

    /// The statements `list` in a place of their own.
    pub fn say(h: *Host, all: []const g.Statement) !g.Range {
        const start = try index(h.statements.items.len);
        try h.statements.appendSlice(h.a, all);
        return .{ .start = start, .len = try index(all.len) };
    }

    pub fn add(h: *Host, block: g.BlockInfo) !g.Block {
        const id = try index(h.blocks.items.len);
        try h.blocks.append(h.a, block);
        return @fromBackingInt(id);
    }

    pub const Into = struct {
        ret: g.Local,
        /// Where the guest returns to. Null where the call never does.
        done: ?g.Block,
        /// Where a panic of the guest goes on.
        unwind: g.Unwind,
        /// The guest runs while unwinding.
        cleanup: bool,
        frame: ?Frame = null,
    };

    pub const Put = struct {
        entry: g.Block,
        /// The first argument.
        args: g.Local,
    };

    /// Appends the blocks of `guest`. `ends.owes(t)` says whether a value of `t` has to be ended.
    ///
    /// This keeps the meaning of the call. The guest runs on locals of its own, returns to where the call returned, and
    /// a panic that left it goes to where a panic of the call went. In a cleanup a second panic ends the program, as
    /// it did when the guest was a function that such a cleanup called.
    pub fn put(h: *Host, guest: *const g.Body, into: Into, ends: anytype) !Put {
        if (guest.statement_origins.len != 0) return error.LocatedInstance;
        const first = try index(h.locals.items.len);
        try h.locals.appendSlice(h.a, guest.locals[1..]);
        const base = try index(h.blocks.items.len);
        const steps = try index(h.projections.items.len);
        var m: Guest(@TypeOf(ends)) = .{ .h = h, .b = guest, .into = into, .ends = ends, .first = first, .base = base, .steps = steps };
        for (guest.projections) |step| try h.projections.append(h.a, if (step == .index) .{ .index = m.home(step.index) } else step);
        // The end of what a frame captured takes blocks of its own, behind these.
        _ = try h.blocks.addManyAsSlice(h.a, guest.blocks.len);
        for (guest.blocks, base..) |block, i| {
            const start = try index(h.statements.items.len);
            for (guest.statements[block.statements.start..][0..block.statements.len]) |st| {
                const made = try mapStatement(&m, st);
                try h.statements.append(h.a, made);
            }
            const len = (try index(h.statements.items.len)) - start;
            m.block = block;
            const crate = guest.crateOf(block);
            const made = try m.terminator(block.terminator);
            h.blocks.items[i] = .{
                .statements = .{ .start = start, .len = len },
                .terminator = made,
                .origin = block.origin,
                .cleanup = block.cleanup or into.cleanup,
                .crate = if (crate == h.b.owner.crate) null else std.math.cast(u16, crate) orelse return error.TooManyDefinitions,
            };
        }
        return .{ .entry = @fromBackingInt(base), .args = @fromBackingInt(first) };
    }

    /// Ends each of `places` in turn and goes to `target`. If one panics, the others still end before `unwind`.
    pub fn endAll(h: *Host, places: []const g.Local, at: g.BlockInfo, target: g.Block, unwind: g.Unwind, ends: anytype) !g.Block {
        var next = target;
        var pad = unwind;
        var i = places.len;
        while (i != 0) {
            i -= 1;
            if (!try ends.owes(h.locals.items[@backingInt(places[i])].ty)) continue;
            var block = at;
            block.statements = .{};
            block.terminator = .{ .drop = .{ .place = .of(places[i]), .target = next, .unwind = pad } };
            next = try h.add(block);
            if (block.cleanup or pad != .cleanup and pad != .resume_) continue;
            block.cleanup = true;
            const on = if (pad == .cleanup) pad.cleanup else on: {
                block.terminator = .unwind_resume;
                break :on try h.add(block);
            };
            block.terminator = .{ .drop = .{ .place = .of(places[i]), .target = on, .unwind = .terminate } };
            pad = .{ .cleanup = try h.add(block) };
        }
        return next;
    }
};

fn Guest(comptime Ends: type) type {
    return struct {
        h: *Host,
        b: *const g.Body,
        into: Host.Into,
        ends: Ends,
        /// What the guest's local 1, block 0 and projection 0 are in the host.
        first: u32,
        base: u32,
        steps: u32,
        block: g.BlockInfo = undefined,

        fn home(m: *const @This(), l: g.Local) g.Local {
            return if (l == .ret) m.into.ret else @fromBackingInt(@backingInt(l) - 1 + m.first);
        }

        pub fn place(m: *@This(), p: g.Place) !g.Place {
            const path: g.Range = .{ .start = m.steps + p.path.start, .len = p.path.len };
            const frame = m.into.frame orelse return .{ .local = m.home(p.local), .path = path };
            if (p.local != receiver) return .{ .local = m.home(p.local), .path = path };
            const steps = m.b.projection(p);
            const field = steps[1].field.index;
            if (field == 0) return .{ .local = frame.state, .path = skip(path, 2) };
            if (field != 1) return .{ .local = frame.kept[field - 2], .path = skip(path, 2) };
            return .{ .local = frame.captured[steps[2].field.index], .path = skip(path, 3) };
        }

        fn skip(path: g.Range, n: u32) g.Range {
            return .{ .start = path.start + n, .len = path.len - n };
        }

        pub fn list(m: *@This(), r: g.Range) !g.Range {
            const start = try index(m.h.operands.items.len);
            for (m.b.operands[r.start..][0..r.len]) |op| {
                const made = try mapOperand(m, op);
                try m.h.operands.append(m.h.a, made);
            }
            return .{ .start = start, .len = r.len };
        }

        pub fn to(m: *@This(), b: g.Block) !g.Block {
            return @fromBackingInt(@backingInt(b) + m.base);
        }

        pub fn targets(m: *@This(), r: g.Range) !g.Range {
            const start = try index(m.h.targets.items.len);
            for (m.b.targets[r.start..][0..r.len]) |x| try m.h.targets.append(m.h.a, .{ .value = x.value, .block = try m.to(x.block) });
            return .{ .start = start, .len = r.len };
        }

        pub fn unwind(m: *@This(), u: g.Unwind) !g.Unwind {
            if (u == .unreachable_) return u;
            if (m.into.cleanup or m.block.cleanup) return if (m.into.unwind == .unreachable_) .unreachable_ else .terminate;
            return switch (u) {
                .resume_ => m.into.unwind,
                .cleanup => |b| .{ .cleanup = try m.to(b) },
                .terminate, .unreachable_ => u,
            };
        }

        fn terminator(m: *@This(), t: g.Terminator) !g.Terminator {
            switch (t) {
                .return_ => return if (m.into.done) |b| .{ .goto = b } else .unreachable_,
                .unwind_resume => return switch (m.into.unwind) {
                    .cleanup => |b| .{ .goto = b },
                    .resume_ => .unwind_resume,
                    .terminate => .unwind_terminate,
                    .unreachable_ => .unreachable_,
                },
                .drop => |x| if (m.into.frame) |frame| if (x.place.local == receiver and x.place.path.len == 2 and m.b.projection(x.place)[1].field.index == 1) {
                    var at = m.block;
                    at.cleanup = at.cleanup or m.into.cleanup;
                    const crate = m.b.crateOf(at);
                    at.crate = if (crate == m.h.b.owner.crate) null else std.math.cast(u16, crate) orelse return error.TooManyDefinitions;
                    return .{ .goto = try m.h.endAll(frame.captured, at, try m.to(x.target), try m.unwind(x.unwind), m.ends) };
                },
                else => {},
            }
            return mapTerminator(m, t);
        }
    };
}

pub fn index(n: usize) !u32 {
    return std.math.cast(u32, n) orelse error.InstanceTooLarge;
}
