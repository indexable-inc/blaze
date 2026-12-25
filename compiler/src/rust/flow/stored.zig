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
const squeeze = @import("../../fast/squeeze.zig");
const bodies = @import("../body/stored.zig");
const flow = @import("mod.zig");
const portable = @import("../types/portable.zig");
const questions = @import("questions.zig");
const Def = ids.Def;
const Worker = @import("../items/mod.zig").CrateDatabase.Worker;
const A = std.mem.Allocator;
const meta = std.meta;

pub const Graph = union(enum) {
    family: Family,
    fault: flow.Fault,
    refused: bodies.Checked.Refused,
};

pub const Family = struct {
    body: Stored,
    /// The closures inside, in the same parameters.
    children: []const Stored,
    /// The body of a constant or static, and it surely has a value: see `sure.zig`.
    sure: bool = false,

    /// `Stored` in a file. The columns lie at `at` after the front, and then the bytes of the questions.
    const Part = struct { head: g.Head, lens: Lens, at: u32, len: u32, asks: ?Asks };
    const Asks = struct { drops: []const questions.Drop, asked: Ends, once: Ends };
    /// How long each is.
    const Ends = std.enums.EnumFieldStruct(questions.Side, u32, null);
    const Lens = struct { locals: u32, projections: u32, operands: u32, statements: u32, blocks: u32, targets: u32 };
    /// The promoted constants of a body are one list, which each of them holds too.
    const Whole = struct { body: Part, promoted: []const Part };
    const Front = struct { body: Whole, children: []const Whole, sure: bool };
    /// What the bytes in a file or an image hold.
    pub const squeezed = [_]type{ Front, Stored.Columns };

    pub fn write(f: *const Family, w: *portable.Writer, scratch: A, item: u32, in_const: bool) !void {
        var rest = w.bytes(scratch);
        const children = try scratch.alloc(Whole, f.children.len);
        const body = try whole(scratch, &rest, &f.body);
        for (f.children, children) |*child, *to| to.* = try whole(scratch, &rest, child);
        var front = w.bytes(scratch);
        try front.one(Front, &.{ .body = body, .children = children, .sure = f.sure });
        try w.row(item, topic(in_const), &.{ front.bytes.items, rest.bytes.items });
    }

    fn topic(in_const: bool) portable.Topic {
        return if (in_const) .graph_in_const else .graph;
    }

    fn whole(scratch: A, rest: anytype, s: *const Stored) !Whole {
        const promoted = try scratch.alloc(Part, s.promoted.len);
        const body = try part(scratch, rest, s);
        for (s.promoted, promoted) |x, *to| to.* = try part(scratch, rest, x);
        return .{ .body = body, .promoted = promoted };
    }

    fn part(scratch: A, rest: anytype, s: *const Stored) !Part {
        const at = rest.bytes.items.len;
        const opened = try s.open(scratch);
        var lens: Lens = undefined;
        inline for (Stored.columns, s.lens) |name, len| {
            @field(lens, name) = len;
            try rest.all(@field(opened, name));
        }
        const end = std.math.cast(u32, rest.bytes.items.len) orelse return error.GapBodySize;
        var out: Part = .{ .head = s.head, .lens = lens, .at = @intCast(at), .len = @intCast(end - at), .asks = null };
        const x = s.questions orelse return out;
        var asks: Asks = .{ .drops = x.drops, .asked = undefined, .once = undefined };
        inline for (.{ questions.Asked, questions.Once }, .{ "asked", "once" }) |V, name| {
            inline for (@field(x, name), comptime meta.fieldNames(Ends)) |bytes, side| {
                const from = rest.bytes.items.len;
                try rest.one(V, &try x.unpack(scratch, V, bytes));
                @field(@field(asks, name), side) = std.math.cast(u32, rest.bytes.items.len - from) orelse
                    return error.GapBodySize;
            }
        }
        out.asks = asks;
        return out;
    }

    /// `a` lives as long as the answer, whose columns stay in the file.
    pub fn read(r: *portable.Record, a: A, item: u32, in_const: bool) portable.Record.Error!?Family {
        const found = r.find(item, topic(in_const)) orelse return null;
        const front = try r.one(a, Front, found.front);
        const children = try a.alloc(Stored, front.children.len);
        for (front.children, children) |*child, *to| to.* = try placedWhole(r, a, child, found.rest);
        const out: Family = .{
            .body = try placedWhole(r, a, &front.body, found.rest),
            .children = children,
            .sure = front.sure,
        };
        if (squeeze.marked) try out.prove(r.ts.allocator());
        return out;
    }

    /// Opens everything once, so that later nobody finds that it cannot be read.
    fn prove(f: *const Family, backing: A) portable.Record.Error!void {
        var arena = std.heap.ArenaAllocator.init(backing);
        defer arena.deinit();
        for ([2][]const Stored{ (&f.body)[0..1], f.children }) |list| {
            for (list) |*s| {
                try s.opens(arena.allocator());
                for (s.promoted) |x| try x.opens(arena.allocator());
            }
        }
    }

    /// Reads the graph from its file from now on, or keeps it in the memory of `a`. `file` is what `read` gave for it.
    pub fn settle(f: *Family, a: A, file: ?*const Family) A.Error!void {
        if (f.body.from != null) return;
        try f.body.settle(a, if (file) |x| &x.body else null);
        for (f.children, 0..) |*child, i| try @constCast(child).settle(a, if (file) |x| &x.children[i] else null);
    }

    fn placedWhole(r: *portable.Record, a: A, w: *const Whole, bytes: []const u8) portable.Record.Error!Stored {
        const promoted = try a.alloc(*const Stored, w.promoted.len);
        for (w.promoted, promoted) |*x, *to| {
            const kept = try a.create(Stored);
            kept.* = try placed(r, a, x, promoted, bytes);
            to.* = kept;
        }
        return placed(r, a, &w.body, promoted, bytes);
    }

    fn placed(
        r: *portable.Record,
        a: A,
        x: *const Part,
        promoted: []const *const Stored,
        bytes: []const u8,
    ) portable.Record.Error!Stored {
        if (x.at > bytes.len or x.len > bytes.len - x.at) return error.TornRecord;
        var out: Stored = .{
            .head = x.head,
            .promoted = promoted,
            .bytes = bytes[x.at..][0..x.len],
            .lens = undefined,
            .from = r,
        };
        inline for (Stored.columns, &out.lens) |name, *len| len.* = @field(x.lens, name);
        const asks = x.asks orelse return out;
        const kept = try a.create(questions.Questions);
        kept.* = .{ .asked = undefined, .once = undefined, .drops = asks.drops, .from = r };
        var rest = bytes[x.at..][x.len..];
        inline for (.{ "asked", "once" }) |name| {
            inline for (&@field(kept, name), comptime meta.fieldNames(Ends)) |*to, side| {
                const len = @field(@field(asks, name), side);
                if (len > rest.len) return error.TornRecord;
                to.* = rest[0..len];
                rest = rest[len..];
            }
        }
        out.questions = kept;
        return out;
    }
};

/// A graph as it waits for its instances. Each needs columns of its own to put its answers into, so what they
/// would copy is kept squeezed, in a tenth of the memory, and opened once per instance.
pub const Stored = struct {
    head: g.Head,
    promoted: []const *const Stored,
    bytes: []const u8,
    lens: [columns.len]u32,
    /// What the columns ask of the arguments. Null for a body that only one instance has, which asks the columns.
    questions: ?*const questions.Questions = null,
    /// `bytes` are in the memory of `Database.passing`: one instance needs them. Its job frees them, see `Queue.prepare`,
    /// and they are empty from then on. A record lane that makes the instance before does not: the program can still
    /// want its own.
    passed: bool = false,
    /// The file that has `bytes`, with numbers of its own. No image has one.
    from: ?*portable.Record = null,

    pub const unsaved = .{"from"};
    const columns = meta.fieldNames(Columns);
    pub const Columns = struct {
        locals: []g.LocalInfo,
        projections: []g.Projection,
        operands: []g.Operand,
        statements: []g.Statement,
        blocks: []g.BlockInfo,
        targets: []g.Target,
    };

    /// The body in the memory of `a`, but for `bytes` in that of `passing`.
    pub fn of(a: A, passing: A, scratch: A, whole: g.Body, promoted: []const *const Stored) !Stored {
        // Only the checks read these, and they are done.
        for ([_]usize{ whole.annotations.len, whole.written.len, whole.claims.len, whole.frozen.len }) |n| {
            std.debug.assert(n == 0);
        }
        var out: Stored = .{
            .head = try bodies.copy(a, g.Head.of(&whole)),
            .promoted = promoted,
            .bytes = undefined,
            .lens = undefined,
        };
        var w: squeeze.Writer = .{ .by = {}, .a = scratch };
        inline for (columns, &out.lens) |name, *len| {
            const column = @field(whole, name);
            len.* = std.math.cast(u32, column.len) orelse return error.GapBodySize;
            try w.all(column);
        }
        out.bytes = try passing.dupe(u8, w.bytes.items);
        return out;
    }

    fn settle(s: *Stored, a: A, file: ?*const Stored) A.Error!void {
        try s.move(a, file);
        // The list is this graph's own, and each constant on it has the same one.
        for (s.promoted, 0..) |x, i| try @constCast(x).move(a, if (file) |y| y.promoted[i] else null);
    }

    fn move(s: *Stored, a: A, file: ?*const Stored) A.Error!void {
        if (file) |x| {
            std.debug.assert(std.mem.eql(u32, &s.lens, &x.lens));
            s.bytes = x.bytes;
            s.from = x.from;
        } else s.bytes = try a.dupe(u8, s.bytes);
        if (s.questions) |x| try @constCast(x).settle(a, if (file) |y| y.questions.? else null);
    }

    pub fn open(s: *const Stored, a: A) !Columns {
        if (s.passed and s.bytes.len == 0) return error.GapPassedBody;
        if (s.from) |record| {
            var reading: portable.Record.Reading = .{ .of = record };
            var r = reading.reader(s.bytes);
            const out = unpack(a, &r, s.lens);
            try reading.sound();
            return out;
        }
        var r: squeeze.Reader = .{ .by = {}, .bytes = s.bytes };
        return unpack(a, &r, s.lens);
    }

    fn unpack(a: A, r: anytype, lens: [columns.len]u32) squeeze.Reader.Error!Columns {
        var out: Columns = undefined;
        inline for (columns, lens) |name, len| {
            const V = meta.Child(@FieldType(Columns, name));
            const column = try a.alloc(V, len);
            try r.all(V, column);
            @field(out, name) = column;
        }
        return out;
    }

    /// The whole graph, but for its promoted constants.
    pub fn body(s: *const Stored, a: A) !g.Body {
        var out: g.Body = undefined;
        const opened = try s.open(a);
        // The header only holds the argument locals. Prefer the full columns.
        // Check-only slices have no stored column and reopen empty.
        inline for (comptime meta.fieldNames(g.Body)) |name| {
            @field(out, name) = if (@hasField(Columns, name))
                @field(opened, name)
            else if (@hasField(g.Head, name))
                @field(s.head, name)
            else
                &.{};
        }
        return out;
    }

    /// `s` was read from a file, so no instance frees it.
    fn opens(s: *const Stored, a: A) portable.Record.Error!void {
        _ = s.open(a) catch |err| switch (err) {
            error.GapPassedBody => unreachable,
            else => |e| return e,
        };
    }

    /// The job of the one instance is done, whoever made that instance and however often.
    pub fn leave(s: *const Stored, passing: anytype) void {
        if (!s.passed or !passing.?.last()) return;
        // A stored answer is read by many and changed only here.
        const it: *Stored = @constCast(s);
        passing.?.until.readers.free(it.bytes);
        it.bytes = &.{};
    }
};

/// `in_const`: see `bodies.twice`. `error.Cycle` when the graph of `d` is what asks.
pub fn graph(q: *Worker, d: Def, in_const: bool) query.Error!*const Graph {
    return @ptrCast(@alignCast(if (in_const and bodies.twice(q, d)) try q.graphInConst(d) else try q.graph(d)));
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

/// What the value of the constant `d` holds, for all of its arguments.
pub fn keeps(q: *Worker, d: Def) query.Error!query.Keeps {
    return switch ((try graph(q, d, false)).*) {
        .family => |f| f.body.head.keeps,
        .fault, .refused => q.failed(d, error.GapFaultedBody),
    };
}

/// For `mono/literal.zig`, whose store entries do not depend on how graphs are built.
pub const constantList = @import("build/mod.zig").constantList;

/// Computes the answer of the topics `graph` and `graphInConst`.
pub fn compute(q: *Worker, d: Def, in_const: bool) query.Error!query.Stored {
    if (q.reads == null) {
        if (q.db.recordOf(d, .graph)) |record| {
            if (try record.miss(?Family, Family.read(record, q.a, d.index, in_const))) |found| {
                const out = try q.a.create(Graph);
                out.* = .{ .family = found };
                return .{ .kind = .graph, .body = out, .final = true, .mapped = true };
            }
        }
    }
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
    if (final) switch ((try bodies.checked(q, d)).*) {
        .body => |*b| {
            const two = bodies.twice(q, d);
            b.leave(q.db, if (in_const and two) .graph_in_const else .graph);
            if (!two) b.leave(q.db, .graph_in_const);
        },
        .faults, .refused => {},
    };
    return .{ .kind = .graph, .body = out, .final = final };
}

fn run(a: A, ts: ty.Types, q: *Worker, d: Def, solved: *flow.Cache, in_const: bool) anyerror!Graph {
    // Its faults are reported by whoever asks for it, and they ask first.
    const body = switch ((try bodies.checked(q, d)).*) {
        .body => |*b| try b.open(a, if (in_const and bodies.twice(q, d)) .graph_in_const else .graph),
        .faults, .refused => return error.GapFaultedBody,
    };
    const checks = in_const or (q.kind(d) != .fn_ and q.kind(d) != .assoc_fn);
    const output = try types.fold.erase(ts, try declared(ts, q, d));
    var children: std.ArrayList(g.Body) = .empty;
    return switch (try flow.family(
        a,
        ts,
        q,
        solved,
        &body.h,
        &body.t,
        output,
        q.db.crates.inReuseKey()[d.crate].options.edition,
        checks,
        &children,
        .whole,
    )) {
        .fault => |f| fault: {
            var kept = f;
            if (f.providers.len != 0) kept.providers = try q.a.dupe(@import("fault.zig").Provider, f.providers);
            break :fault .{ .fault = kept };
        },
        .body => |b| family: {
            var out = try keep(q.a, if (q.db.passing) |p| switch (p.until) {
                .file => .{ .settles = p.of(d, .instance) },
                // A program takes the inlined functions that nobody called after all others.
                .readers => if (!in_const and try once(q, d))
                    .{ .once = p.of(d, if (@import("../items/data.zig").inlined(q, d)) .end else .instance) }
                else
                    .stays,
            } else .stays, a, .{ .global = ts.global }, q, b, children.items);
            out.sure = (q.kind(d) == .const_ or q.kind(d) == .static) and @import("sure.zig").sure(q, &b);
            break :family .{ .family = out };
        },
    };
}

/// Whether a program that is made of the graph of `d` reads it for one instance and nothing else. Lifetimes make no
/// instances, and each closure inside has one where the function has.
fn once(q: *Worker, d: Def) !bool {
    // A later quote can still reach this graph through any callee's effect row.
    if (q.db.quotes) return false;
    if (q.kind(d) != .fn_ and q.kind(d) != .assoc_fn) return false;
    // Each loop over a walk puts the walk's graph into its own: see `mono/walk.zig`.
    if ((try q.signature(d)).is_gen) return false;
    const params = try q.generics(d);
    for (0..params.count()) |i| if (params.at(@intCast(i)).sort != .region) return false;
    // Any number of constants can call it.
    return bodies.twice(q, d) or !try constant(q, d);
}

/// Whether a constant may be able to call the function `d`, as `constItem` has it, for some arguments.
pub fn constant(q: *Worker, d: Def) !bool {
    if ((try q.signature(d)).constness == .const_) return true;
    if (q.kind(d) != .assoc_fn) return false;
    const owner = q.parent(d) orelse return false;
    return switch (q.kind(owner)) {
        .impl => if ((try q.impl(owner)).trait) |header| header.constness == .const_ else false,
        .trait => (try q.trait(owner)).flags.const_,
        else => false,
    };
}

/// How long the columns are needed.
pub const Room = union(enum) {
    /// As long as the answer.
    stays,
    /// Until a file has them.
    settles: A,
    /// Until the one instance is made, which needs no stored questions.
    once: A,
};

/// The family in memory of its own, without what only the checks read. `ts` makes types that live as long.
pub fn keep(a: A, room: Room, scratch: A, ts: ty.Types, q: *Worker, body: g.Body, children: []const g.Body) !Family {
    const rest = try a.alloc(Stored, children.len);
    for (children, rest) |child, *slot| slot.* = try own(a, room, scratch, ts, q, child);
    return .{ .body = try own(a, room, scratch, ts, q, body), .children = rest };
}

fn own(a: A, room: Room, scratch: A, ts: ty.Types, q: *Worker, body: g.Body) !Stored {
    // Every promoted constant can name every other one, so all of them hold the same list.
    const promoted = try a.alloc(*const Stored, body.promoted.len);
    for (body.promoted, promoted) |inner, *slot| {
        const kept = try a.create(Stored);
        kept.* = try alone(a, room, scratch, ts, q, inner.*, promoted);
        slot.* = kept;
    }
    return alone(a, room, scratch, ts, q, body, promoted);
}

/// The body in memory of its own, with its questions.
pub fn alone(
    a: A,
    room: Room,
    scratch: A,
    ts: ty.Types,
    q: *Worker,
    body: g.Body,
    promoted: []const *const Stored,
) !Stored {
    var out = body;
    out.annotations = &.{};
    out.written = &.{};
    out.claims = &.{};
    out.frozen = &.{};
    out.promoted = &.{};
    if (bodies.lent(out)) return error.GapUnsettledBody;
    const passing = switch (room) {
        .stays => a,
        .settles => |p| p,
        .once => |p| {
            var stored = try Stored.of(a, p, scratch, out, promoted);
            stored.passed = true;
            return stored;
        },
    };
    var stored = try Stored.of(a, passing, scratch, out, promoted);
    const asked = try a.create(questions.Questions);
    asked.* = try .of(a, passing, scratch, &try questions.list(scratch, ts, q, &out));
    stored.questions = asked;
    return stored;
}
