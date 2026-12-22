//! The one home of a control flow graph. A body is built, proved and given its drops once per
//! database, for the parameters of its item. What an instance's arguments decide stays a question in it:
//! - `.drop`: whether the place's type owes anything, and which function ends it;
//! - a type, a constant, or a callee that names a parameter or a projection;
//! - the locals from `Body.owing` on, which are dead where no drop they serve is owed.
//! What the key of a result has to hold is what `body/stored.zig` lists for its checked body.
const std = @import("std");
const g = @import("graph.zig");
const ids = @import("../ids.zig");
const ty = @import("../types/ty.zig");
const types = @import("../types/mod.zig");
const query = @import("../types/query.zig");
const bodies = @import("../body/stored.zig");
const flow = @import("mod.zig");
const Def = ids.Def;
const Worker = @import("../items/mod.zig").CrateDatabase.Worker;
const A = std.mem.Allocator;

pub const Graph = union(enum) {
    family: Family,
    fault: flow.Fault,
    refused: bodies.Checked.Refused,
};

pub const Family = struct {
    body: g.Body,
    /// The closures inside, in the same parameters.
    children: []const g.Body,
};

/// `in_const`: with the overflow checks of a constant. Only functions have two graphs, and only a
/// function without them can run in the program. `error.Cycle` when the graph of `d` is what asks.
pub fn graph(q: *Worker, d: Def, in_const: bool) query.Error!*const Graph {
    const both = q.kind(d) == .fn_ or q.kind(d) == .assoc_fn;
    return @ptrCast(@alignCast(if (both and in_const) try q.graphInConst(d) else try q.graph(d)));
}

/// What the body of `d` has to produce, as its item declares it.
pub fn declared(ts: ty.Types, q: *Worker, d: Def) !ty.Ty {
    return switch (q.kind(d)) {
        .fn_, .assoc_fn => {
            const list = ts.items(ts.get((try q.signature(d)).sig).sig.tys);
            return list[list.len - 1].term();
        },
        .const_, .assoc_const, .anon_const, .static => try q.typeOf(d),
        .global_asm => .never,
        else => error.GapGraphOwner,
    };
}

/// Computes the answer of the topics `graph` and `graphInConst`.
pub fn compute(q: *Worker, d: Def, in_const: bool) query.Error!query.Stored {
    const room = try bodies.Room.enter(q);
    defer room.depth -= 1;
    const crate = q.current;
    const lender = q.types;
    defer {
        q.current = crate;
        q.types = lender;
    }
    q.current = d.owner();
    q.types = q.db.types;
    const mark = q.mark();
    const cycles = q.cycles;
    const ts: ty.Types = .{ .global = q.db.types.global, .local = &room.local };
    const out = try q.a.create(Graph);
    var final = true;
    if (run(room.arena.allocator(), ts, q, d, &room.solved, in_const)) |made| {
        out.* = made;
        if (made != .family) final = q.cycles == cycles;
    } else |err| {
        if (err == error.OutOfMemory) return error.OutOfMemory;
        out.* = .{ .refused = .{ .err = err, .cause = q.since(mark), .why = q.behind(err) } };
        final = q.cycles == cycles and err != error.Cycle;
    }
    return .{ .kind = .graph, .body = out, .final = final };
}

fn run(a: A, ts: ty.Types, q: *Worker, d: Def, solved: *flow.Cache, in_const: bool) anyerror!Graph {
    // Its faults are reported by whoever asks for it, and they ask first.
    const body = switch ((try bodies.checked(q, d)).*) {
        .body => |*b| b,
        .fault, .refused => return error.GapFaultedBody,
    };
    const checks = in_const or (q.kind(d) != .fn_ and q.kind(d) != .assoc_fn);
    const output = try types.fold.erase(ts, try declared(ts, q, d));
    var children: std.ArrayList(g.Body) = .empty;
    return switch (try flow.family(a, ts, q, solved, &body.h, &body.t, output, q.db.crates[d.crate].options.edition, checks, &children, .whole)) {
        .fault => |f| .{ .fault = f },
        .body => |b| .{ .family = try keep(q.a, a, .{ .global = ts.global }, q, b, children.items) },
    };
}

/// The family in memory of its own, without what only the checks read. `ts` makes types that live as long.
pub fn keep(a: A, scratch: A, ts: ty.Types, q: *Worker, body: g.Body, children: []const g.Body) !Family {
    const rest = try a.alloc(g.Body, children.len);
    for (children, rest) |child, *slot| slot.* = try own(a, scratch, ts, q, child);
    return .{ .body = try own(a, scratch, ts, q, body), .children = rest };
}

fn own(a: A, scratch: A, ts: ty.Types, q: *Worker, body: g.Body) !g.Body {
    var out = try alone(a, scratch, ts, q, body);
    // Every promoted constant can name every other one, so all of them hold the same list.
    const promoted = try a.alloc(*const g.Body, body.promoted.len);
    for (body.promoted, promoted) |inner, *slot| {
        const kept = try a.create(g.Body);
        kept.* = try alone(a, scratch, ts, q, inner.*);
        kept.promoted = promoted;
        slot.* = kept;
    }
    out.promoted = promoted;
    return out;
}

/// The body in memory of its own, beside the promoted constants that it had.
pub fn alone(a: A, scratch: A, ts: ty.Types, q: *Worker, body: g.Body) !g.Body {
    var out = body;
    out.promoted = &.{};
    out.annotations = &.{};
    out.written = &.{};
    out.claims = &.{};
    out.frozen = &.{};
    out.questions = null;
    if (bodies.lent(out)) return error.GapUnsettledBody;
    out = try bodies.copy(a, out);
    out.promoted = body.promoted;
    out.questions = try @import("questions.zig").list(a, scratch, ts, q, &out);
    return out;
}
