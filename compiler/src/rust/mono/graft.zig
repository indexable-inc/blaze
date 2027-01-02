//! Puts the graph of one instance into that of another, where a call or a drop stood. A coroutine's functions work on
//! its frame through a pointer. Put in place, each field of the frame becomes a local of the host, so nothing has an
//! address that the program does not take itself.
const std = @import("std");
const g = @import("../flow/graph.zig");
const ty = @import("../types/ty.zig");
const A = std.mem.Allocator;
const List = std.ArrayList;
const T = ty.Ty;
const Ends = @import("inert.zig").Ends;
const assert = std.debug.assert;

const flow = @import("../flow/visit.zig");

/// `st` with its places from `m.place` and its lists of operands from `m.list`.
pub fn mapStatement(m: anytype, st: g.Statement) !g.Statement {
    return switch (st) {
        .assign => |x| .{ .assign = .{ .value = try mapValue(m, x.value), .place = try m.place(x.place) } },
        .set_discriminant => |x| .{ .set_discriminant = .{ .place = try m.place(x.place), .variant = x.variant } },
        .storage_live => |l| .{ .storage_live = (try m.place(.of(l))).local },
        .storage_dead => |l| .{ .storage_dead = (try m.place(.of(l))).local },
        .assume => |op| .{ .assume = try op.at(m) },
        .copy_nonoverlapping => |x| .{ .copy_nonoverlapping = .{
            .from = try x.from.at(m),
            .to = try x.to.at(m),
            .count = try x.count.at(m),
        } },
        .fake_read, .ascribe, .mention => error.BorrowStatementAfterLowering,
    };
}

fn mapValue(m: anytype, v: g.Rvalue) !g.Rvalue {
    var out = v;
    switch (out) {
        .use => |*x| x.* = try x.*.at(m),
        inline .repeat, .cast, .unary => |*x| x.value = try x.value.at(m),
        inline .ref, .raw_ref => |*x| x.place = try m.place(x.place),
        inline .binary, .checked, .unchecked => |*x| {
            x.lhs = try x.lhs.at(m);
            x.rhs = try x.rhs.at(m);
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
            x.value = try x.value.at(m);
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
            x.callee = try x.callee.at(m);
            x.args = try m.list(x.args);
            x.dest = try m.place(x.dest);
            if (x.target) |to| x.target = try m.to(to);
            x.unwind = try m.unwind(x.unwind);
        },
        .assert => |*x| {
            x.cond = try x.cond.at(m);
            x.target = try m.to(x.target);
            x.unwind = try m.unwind(x.unwind);
            switch (x.message) {
                .bounds => |*s| {
                    s.len = try s.len.at(m);
                    s.index = try s.index.at(m);
                },
                .misaligned => |*s| {
                    s.required = try s.required.at(m);
                    s.found = try s.found.at(m);
                },
                .invalid_enum => |*op| op.* = try op.*.at(m),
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
                const op = try m.h.operands.items[i].at(m);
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

/// The frame, as a function of a walk is given it.
pub const receiver: g.Local = @fromBackingInt(1);

/// Where the fields of a coroutine's frame are in the host. See `flow/drops/coroutine.zig`.
pub const Frame = struct {
    /// The local that held the walk, for `Origins` in apart.zig: all the others here were taken out of it.
    whole: g.Local,
    state: g.Local,
    /// What the coroutine captured, each on its own.
    captured: []const g.Local,
    /// The locals that a suspension keeps: field 2 and on.
    kept: []const g.Local,
};

/// Whether the function of a coroutine touches its frame field by field only, so that `Host.put` can take it apart.
pub fn fits(b: *const g.Body) !bool {
    if (b.args != 1 or b.spread or b.asms.len != 0 or b.frame == null or b.session.len != 0) return false;
    const Check = struct {
        b: *const g.Body,
        ok: *bool,

        pub fn at(s: @This(), p: g.Place, how: flow.How) !void {
            if (p.local != receiver) return;
            const steps = s.b.projection(p);
            if (steps.len < 2 or steps[0] != .deref or steps[1] != .field) {
                s.ok.* = false;
            } else if (steps[1].field.index == 1) {
                // One that never ran still has what it captured, and all of that ends at once.
                if (if (steps.len == 2) how != .drop else steps[2] != .field) s.ok.* = false;
            }
        }
    };
    var ok = true;
    const check: Check = .{ .b = b, .ok = &ok };
    for (b.blocks) |block| {
        for (b.statementsOf(block)) |st| try flow.visit(b, st, check);
        if (block.terminator == .tail_call or
            block.terminator == .drop and block.terminator.drop.shell and block.terminator.drop.place.local == receiver)
        {
            return false;
        }
        try flow.visit(b, block.terminator, check);
    }
    return ok;
}

/// Whether `t` ends all that the frame captured, which `fits` allows at once only.
fn endsCaptured(b: *const g.Body, t: g.Terminator) bool {
    if (t != .drop or t.drop.place.local != receiver or t.drop.place.path.len != 2) return false;
    const field = b.projection(t.drop.place)[1];
    return field == .field and field.field.index == 1;
}

/// The most blocks that `put` adds for a function of a walk, if the end of all that the frame captured takes `ending`.
pub fn sizeMax(b: *const g.Body, ending: usize) usize {
    var n = b.blocks.len;
    for (b.blocks) |block| n += if (endsCaptured(b, block.terminator)) ending else 0;
    return n;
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
    /// What `over` was said of.
    marked: std.AutoHashMapUnmanaged(g.Local, void) = .empty,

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

    /// Says at the end of `to` that `whole` ends there: see `Origins` in apart.zig.
    pub fn over(h: *Host, to: *List(g.Statement), whole: g.Local) !void {
        try h.marked.put(h.a, whole, {});
        try to.append(h.a, .{ .storage_dead = whole });
    }

    /// Takes away all that `over` said.
    pub fn unmark(h: *Host) !void {
        var all: List(g.Statement) = .empty;
        for (h.blocks.items) |*block| {
            all.clearRetainingCapacity();
            for (h.list(block.statements)) |st| {
                if (st == .storage_dead and h.marked.contains(st.storage_dead)) continue;
                try all.append(h.a, st);
            }
            if (all.items.len != block.statements.len) block.statements = try h.say(all.items);
        }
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

    /// Appends the blocks of `guest`.
    ///
    /// This keeps the meaning of the call. The guest runs on locals of its own, returns to where the call returned, and
    /// a panic that left it goes to where a panic of the call went. In a cleanup a second panic ends the program, as
    /// it did when the guest was a function that such a cleanup called.
    pub fn put(h: *Host, guest: *const g.Body, into: Into, ends: *Ends) !Put {
        if (guest.statement_origins.len != 0) return error.LocatedInstance;
        const first = try index(h.locals.items.len);
        try h.locals.appendSlice(h.a, guest.locals[1..]);
        const base = try index(h.blocks.items.len);
        const steps = try index(h.projections.items.len);
        var m: Guest = .{
            .h = h,
            .b = guest,
            .into = into,
            .ends = ends,
            .first = first,
            .base = base,
            .steps = steps,
        };
        for (guest.projections) |step| {
            try h.projections.append(h.a, if (step == .index) .{ .index = m.home(step.index) } else step);
        }
        // The end of what a frame captured takes blocks of its own, behind these.
        _ = try h.blocks.addManyAsSlice(h.a, guest.blocks.len);
        for (guest.blocks, base..) |block, i| {
            const start = try index(h.statements.items.len);
            for (guest.statementsOf(block)) |st| {
                const made = try mapStatement(&m, st);
                try h.statements.append(h.a, made);
            }
            const crate = guest.crateOf(block);
            m.block = block;
            m.block.cleanup = block.cleanup or into.cleanup;
            m.block.crate = if (crate == h.b.owner.crate)
                null
            else
                std.math.cast(u16, crate) orelse return error.TooManyDefinitions;
            // It can still say behind these statements that the walk is over, so their number is only known after it.
            m.block.terminator = try m.terminator(block.terminator);
            m.block.statements = .{ .start = start, .len = (try index(h.statements.items.len)) - start };
            h.blocks.items[i] = m.block;
        }
        return .{ .entry = @fromBackingInt(base), .args = @fromBackingInt(first) };
    }

    /// The most blocks that `endAll` adds for `n` values that have to be ended: one for each, and where a panic goes on
    /// behind it one more for each and one for that way's end.
    pub fn endMax(n: usize, unwinds: bool) usize {
        return if (n == 0) 0 else if (unwinds) 2 * n + 1 else n;
    }

    /// Ends each of `parts` in turn and goes to `target`. If one panics, the others still end before `unwind`. An end
    /// that does nothing is left out, so whoever goes to the block that this gives says first what is `over`.
    pub fn endAll(
        h: *Host,
        parts: []const g.Local,
        at: g.BlockInfo,
        target: g.Block,
        unwind: g.Unwind,
        ends: *Ends,
    ) !g.Block {
        var next = target;
        var pad = unwind;
        const blocks = h.blocks.items.len;
        var owed: usize = 0;
        defer assert(h.blocks.items.len - blocks <= endMax(owed, unwind == .cleanup or unwind == .resume_));
        var i = parts.len;
        while (i != 0) {
            i -= 1;
            const t = h.locals.items[@backingInt(parts[i])].ty;
            try ends.demand(t, try ends.of(t) orelse continue);
            owed += 1;
            var block = at;
            block.statements = .{};
            block.terminator = .{ .drop = .{ .place = .of(parts[i]), .target = next, .unwind = pad } };
            next = try h.add(block);
            if (block.cleanup or pad != .cleanup and pad != .resume_) continue;
            block.cleanup = true;
            const on = if (pad == .cleanup) pad.cleanup else on: {
                block.terminator = .unwind_resume;
                break :on try h.add(block);
            };
            block.terminator = .{ .drop = .{ .place = .of(parts[i]), .target = on, .unwind = .terminate } };
            pad = .{ .cleanup = try h.add(block) };
        }
        return next;
    }
};

const Guest = struct {
    h: *Host,
    b: *const g.Body,
    into: Host.Into,
    ends: *Ends,
    /// What the guest's local 1, block 0 and projection 0 are in the host.
    first: u32,
    base: u32,
    steps: u32,
    /// The block that is put, as one of the host: its crate, and whether it runs while unwinding.
    block: g.BlockInfo = undefined,

    fn home(m: *const Guest, l: g.Local) g.Local {
        return if (l == .ret) m.into.ret else @fromBackingInt(@backingInt(l) - 1 + m.first);
    }

    pub fn place(m: *Guest, p: g.Place) !g.Place {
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

    pub fn list(m: *Guest, r: g.Range) !g.Range {
        const start = try index(m.h.operands.items.len);
        for (m.b.operands[r.start..][0..r.len]) |op| {
            const made = try op.at(m);
            try m.h.operands.append(m.h.a, made);
        }
        return .{ .start = start, .len = r.len };
    }

    pub fn to(m: *Guest, b: g.Block) !g.Block {
        return @fromBackingInt(@backingInt(b) + m.base);
    }

    pub fn targets(m: *Guest, r: g.Range) !g.Range {
        const start = try index(m.h.targets.items.len);
        for (m.b.targets[r.start..][0..r.len]) |x| {
            try m.h.targets.append(m.h.a, .{ .value = x.value, .block = try m.to(x.block) });
        }
        return .{ .start = start, .len = r.len };
    }

    pub fn unwind(m: *Guest, u: g.Unwind) !g.Unwind {
        if (u == .unreachable_) return u;
        if (m.block.cleanup) {
            return if (m.into.unwind == .unreachable_) .unreachable_ else .terminate;
        }
        return switch (u) {
            .resume_ => m.into.unwind,
            .cleanup => |b| .{ .cleanup = try m.to(b) },
            .terminate, .unreachable_ => u,
        };
    }

    fn terminator(m: *Guest, t: g.Terminator) !g.Terminator {
        switch (t) {
            .return_ => return if (m.into.done) |b| .{ .goto = b } else .unreachable_,
            .unwind_resume => return switch (m.into.unwind) {
                .cleanup => |b| .{ .goto = b },
                .resume_ => .unwind_resume,
                .terminate => .unwind_terminate,
                .unreachable_ => .unreachable_,
            },
            .drop => |x| if (m.into.frame) |frame| if (endsCaptured(m.b, t)) {
                try m.h.over(&m.h.statements, frame.whole);
                return .{ .goto = try m.h.endAll(
                    frame.captured,
                    m.block,
                    try m.to(x.target),
                    try m.unwind(x.unwind),
                    m.ends,
                ) };
            },
            else => {},
        }
        return mapTerminator(m, t);
    }
};

pub fn index(n: usize) !u32 {
    return std.math.cast(u32, n) orelse error.InstanceTooLarge;
}
