//! Every place that a statement or a terminator of a graph touches, and the blocks that follow one.
const std = @import("std");
const g = @import("graph.zig");
const A = std.mem.Allocator;
const Set = std.DynamicBitSetUnmanaged;

/// How a statement or a terminator touches a place. `borrow` makes a reference, which nobody uses once the place moves
/// away or ends. `raw` takes the address, and nothing says how long that is used.
pub const How = enum { write, set, copy, move, borrow, raw, tag, drop, result, live, dead, index };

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
                .ref => |x| try v.place(x.place, .borrow),
                .raw_ref => |x| try v.place(x.place, .raw),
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
                    if (x.with) |w| if (w == .call) try v.place(w.call.context, .raw);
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
pub fn successors(
    targets: []const g.Target,
    t: g.Terminator,
    state: anytype,
    comptime each: fn (@TypeOf(state), g.Block) A.Error!void,
) !void {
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

/// The blocks that control comes to, each once: `each` takes what `successors` finds, and `next` gives it back.
pub const Reach = struct {
    a: A,
    seen: Set,
    work: std.ArrayList(g.Block) = .empty,

    pub fn of(a: A, blocks: usize) !Reach {
        return .{ .a = a, .seen = try .initEmpty(a, blocks) };
    }

    pub fn each(r: *Reach, to: g.Block) A.Error!void {
        if (r.seen.isSet(@backingInt(to))) return;
        r.seen.set(@backingInt(to));
        try r.work.append(r.a, to);
    }

    pub fn next(r: *Reach) ?g.Block {
        return r.work.pop();
    }
};

/// A statement of a graph, or the terminator behind the last one.
pub const Site = struct { block: u32, statement: u32 };

/// Whether what is visited is of `set`.
const Touch = struct {
    set: *const Set,
    hit: bool = false,

    pub fn at(s: *@This(), p: g.Place, _: How) !void {
        if (s.set.isSet(@backingInt(p.local))) s.hit = true;
    }
};

pub fn involves(b: *const g.Body, node: anytype, set: *const Set) !bool {
    var touch: Touch = .{ .set = set };
    try visit(b, node, &touch);
    return touch.hit;
}

/// The same for all of `block`.
pub fn blockInvolves(b: *const g.Body, block: g.BlockInfo, set: *const Set) !bool {
    for (b.statementsOf(block)) |st| if (try involves(b, st, set)) return true;
    return involves(b, block.terminator, set);
}

/// Whether what `value` is made of is of `set`.
pub fn readsOneOf(b: *const g.Body, value: g.Rvalue, set: *const Set) !bool {
    var touch: Touch = .{ .set = set };
    try reads(b, value, &touch);
    return touch.hit;
}

/// Whether `t` ends one of `locals`, all of it.
pub fn endsOneOf(t: g.Terminator, locals: *const Set) bool {
    return t == .drop and t.drop.place.path.len == 0 and locals.isSet(@backingInt(t.drop.place.local));
}

/// `x` where the statement is `to = move x`, with all of `to`.
pub fn taken(st: g.Statement) ?struct { to: g.Local, from: g.Place } {
    if (st != .assign or st.assign.place.path.len != 0 or st.assign.value != .use or st.assign.value.use != .move) {
        return null;
    }
    return .{ .to = st.assign.place.local, .from = st.assign.value.use.move };
}

/// The same with all of `x` too.
pub fn moved(st: g.Statement) ?struct { to: g.Local, from: g.Local } {
    const x = taken(st) orelse return null;
    return if (x.from.path.len == 0) .{ .to = x.to, .from = x.from.local } else null;
}
