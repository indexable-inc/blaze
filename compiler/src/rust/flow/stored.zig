//! The one home of a control flow graph. A body is built, proved and given its drops once per
//! database, for the parameters of its item. What an instance's arguments decide stays a question in it:
//! - `.drop`: whether the place's type owes anything, and which function ends it;
//! - a type, a constant, or a callee that names a parameter or a projection;
//! - the locals from `Body.owing` on, which are dead where no drop they serve is owed.
//! A graph is only ever of a body whose borrows were proved, here or by a program on the same layer (`../proofs.zig`).
//! What the key of a result has to hold is what `body/stored.zig` lists for its checked body.
const std = @import("std");
const g = @import("graph.zig");
const ids = @import("../ids.zig");
const ty = @import("../types/ty.zig");
const types = @import("../types/mod.zig");
const query = @import("../types/query.zig");
const squeeze = @import("../../fast/squeeze.zig");
const bodies = @import("../body/stored.zig");
const flow = @import("mod.zig");
const Proofs = @import("../proofs.zig").Proofs;
const Def = ids.Def;
const Worker = @import("../items/mod.zig").CrateDatabase.Worker;
const A = std.mem.Allocator;

pub const Graph = union(enum) {
    family: Family,
    fault: flow.Fault,
    refused: bodies.Checked.Refused,
};

pub const Family = struct {
    body: Stored,
    /// The closures inside, in the same parameters.
    children: []const Stored,
};

/// A graph as it waits for its instances. Each needs columns of its own to put its answers into, so what they
/// would copy is kept squeezed, in a tenth of the memory, and opened once per instance.
pub const Stored = struct {
    /// Without `promoted` and what `Columns` lists, which are empty here.
    head: g.Body,
    promoted: []const *const Stored,
    bytes: []const u8,
    lens: [columns.len]u32,

    const columns = std.meta.fieldNames(Columns);
    pub const Columns = struct { projections: []g.Projection, operands: []g.Operand, statements: []g.Statement, blocks: []g.BlockInfo };

    /// The body in the memory of `a`.
    pub fn of(a: A, scratch: A, whole: g.Body, promoted: []const *const Stored) !Stored {
        var out: Stored = .{ .head = whole, .promoted = promoted, .bytes = undefined, .lens = undefined };
        out.head.promoted = &.{};
        out.head.questions = null;
        var w: squeeze.Writer = .{ .a = scratch };
        inline for (columns, &out.lens) |name, *len| {
            const column = @field(whole, name);
            len.* = std.math.cast(u32, column.len) orelse return error.GapBodySize;
            try w.all(column);
            @field(out.head, name) = &.{};
        }
        out.head = try bodies.copy(a, out.head);
        out.bytes = try a.dupe(u8, w.bytes.items);
        return out;
    }

    pub fn open(s: *const Stored, a: A) !Columns {
        var out: Columns = undefined;
        var r: squeeze.Reader = .{ .bytes = s.bytes };
        inline for (columns, s.lens) |name, len| {
            const V = std.meta.Child(@FieldType(Columns, name));
            const column = try a.alloc(V, len);
            r.all(V, column);
            @field(out, name) = column;
        }
        return out;
    }

    /// The whole graph, but for its promoted constants.
    pub fn body(s: *const Stored, a: A) !g.Body {
        var out = s.head;
        const opened = try s.open(a);
        inline for (columns) |name| @field(out, name) = @field(opened, name);
        return out;
    }
};

/// `in_const`: with the overflow checks of a constant. Only a function whose own code has none has two graphs. `error.Cycle` when the graph of `d` is what asks.
pub fn graph(q: *Worker, d: Def, in_const: bool) query.Error!*const Graph {
    const both = (q.kind(d) == .fn_ or q.kind(d) == .assoc_fn) and !flow.overflows(q, d);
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
        .body => |*b| try b.open(a),
        .fault, .refused => return error.GapFaultedBody,
    };
    const checks = in_const or (q.kind(d) != .fn_ and q.kind(d) != .assoc_fn);
    const output = try types.fold.erase(ts, try declared(ts, q, d));
    var children: std.ArrayList(g.Body) = .empty;
    // How long the borrows in a constant last is an answer that other bodies read, so each program finds it. A crate in
    // the layer of the program may have a number that means another crate to others.
    const shared = if (q.kind(d) != .anon_const and ts.global.layerOfDef(d) != ts.global.own) q.db.proofs else null;
    const key: Proofs.Key = .{ .def = d, .in_const = in_const, .obligations = q.db.obligations };
    const proved = if (shared) |p| p.has(key) else false;
    return switch (try flow.family(a, ts, q, solved, &body.h, &body.t, output, q.db.crates[d.crate].options.edition, checks, &children, if (proved) .graph else .whole)) {
        .fault => |f| .{ .fault = f },
        .body => |b| {
            const kept = try keep(q.a, a, .{ .global = ts.global }, q, b, children.items);
            if (shared) |p| if (!proved) try p.add(key);
            return .{ .family = kept };
        },
    };
}

/// The family in memory of its own, without what only the checks read. `ts` makes types that live as long.
pub fn keep(a: A, scratch: A, ts: ty.Types, q: *Worker, body: g.Body, children: []const g.Body) !Family {
    const rest = try a.alloc(Stored, children.len);
    for (children, rest) |child, *slot| slot.* = try own(a, scratch, ts, q, child);
    return .{ .body = try own(a, scratch, ts, q, body), .children = rest };
}

fn own(a: A, scratch: A, ts: ty.Types, q: *Worker, body: g.Body) !Stored {
    // Every promoted constant can name every other one, so all of them hold the same list.
    const promoted = try a.alloc(*const Stored, body.promoted.len);
    for (body.promoted, promoted) |inner, *slot| {
        const kept = try a.create(Stored);
        kept.* = try alone(a, scratch, ts, q, inner.*, promoted);
        slot.* = kept;
    }
    return alone(a, scratch, ts, q, body, promoted);
}

/// The body in memory of its own, with its questions.
pub fn alone(a: A, scratch: A, ts: ty.Types, q: *Worker, body: g.Body, promoted: []const *const Stored) !Stored {
    var out = body;
    out.annotations = &.{};
    out.written = &.{};
    out.claims = &.{};
    out.frozen = &.{};
    out.promoted = &.{};
    if (bodies.lent(out)) return error.GapUnsettledBody;
    var stored = try Stored.of(a, scratch, out, promoted);
    stored.head.questions = try @import("questions.zig").list(a, scratch, ts, q, &out);
    return stored;
}
