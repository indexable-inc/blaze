//! Leaves out of a lowered graph whatever does nothing: a drop that ends nothing, with its flag, the tag
//! that it reads and a landing pad that only resumes, then dead blocks and lone jumps. Flow tidies each
//! graph once. A generic graph still asks whether a type owes a drop, and `settle` makes the graph
//! for one set of answers, which all instances with these answers share.
const std = @import("std");
const g = @import("../graph.zig");
const A = std.mem.Allocator;

/// `context.owes(drop)`: whether the drop ends anything for these arguments.
pub fn settle(a: A, b: g.Body, context: anytype) !g.Body {
    var blocks: ?[]g.BlockInfo = null;
    for (b.blocks, 0..) |block, i| {
        if (block.terminator != .drop or try context.owes(block.terminator.drop)) continue;
        if (blocks == null) blocks = try a.dupe(g.BlockInfo, b.blocks);
        blocks.?[i].terminator = .{ .goto = block.terminator.drop.target };
    }
    // Where every drop ends something, the generic graph has no question left.
    return run(a, b, blocks orelse return b);
}

pub fn tidy(a: A, b: g.Body) !g.Body {
    return run(a, b, try a.dupe(g.BlockInfo, b.blocks));
}

/// For a slice of a graph. Include writes, but only count argument lists
/// that a remaining statement or terminator still uses.
pub fn mentions(a: A, b: g.Body) ![]const u32 {
    var scan: Graph = .{ .a = a, .b = b, .blocks = &.{}, .targets = &.{} };
    scan.b.owing = 0;
    scan.reads = try a.alloc(u32, b.locals.len);
    @memset(scan.reads, 0);
    for (b.projections) |step| scan.read(step);
    for (b.statements) |stmt| {
        scan.read(stmt);
        if (stmt == .assign and stmt.assign.value == .aggregate) {
            const fields = stmt.assign.value.aggregate.fields;
            for (b.operands[fields.start..][0..fields.len]) |op| scan.read(op);
        }
    }
    for (b.blocks) |block| {
        scan.read(block.terminator);
        if (block.terminator == .call) {
            const args = block.terminator.call.args;
            for (b.operands[args.start..][0..args.len]) |op| scan.read(op);
        }
        if (block.terminator == .tail_call) {
            const args = block.terminator.tail_call.args;
            for (b.operands[args.start..][0..args.len]) |op| scan.read(op);
        }
    }
    return scan.reads;
}

fn run(a: A, b: g.Body, blocks: []g.BlockInfo) !g.Body {
    var s: Graph = .{ .a = a, .b = b, .blocks = blocks, .targets = try a.dupe(g.Target, b.targets) };
    s.b.blocks = s.blocks;
    s.b.targets = s.targets;
    const own = @min(b.owing, b.locals.len);
    s.reads = try a.alloc(u32, b.locals.len - own);
    s.final = try a.alloc(?g.Block, b.blocks.len);
    s.path = try a.alloc(bool, b.blocks.len);
    @memset(s.path, false);
    s.live = try a.alloc(bool, b.blocks.len);
    s.todo = try a.alloc(u32, b.blocks.len);
    // Each round but the last removes a switch.
    while (true) {
        try s.reach();
        s.count();
        if (!try s.thread()) break;
    }
    // Threading left blocks behind that nothing enters now.
    try s.reach();
    try s.compact();
    var used: usize = 0;
    for (s.reads, 1..) |n, i| {
        if (n != 0) {
            used = i;
        }
    }
    // A teardown call writes a unit that nothing reads.
    for (s.blocks) |block| {
        if (block.terminator == .call) {
            const l = @backingInt(block.terminator.call.dest.local);
            if (l >= own) used = @max(used, l - own + 1);
        }
    }
    s.b.locals = b.locals[0 .. own + used];
    return s.b;
}

const Graph = struct {
    a: A,
    b: g.Body,
    blocks: []g.BlockInfo,
    targets: []g.Target,
    /// How often live code reads each local that belongs to drops.
    reads: []u32 = &.{},
    final: []?g.Block = &.{},
    path: []bool = &.{},
    live: []bool = &.{},
    todo: []u32 = &.{},

    fn reach(s: *Graph) !void {
        @memset(s.live, false);
        s.live[0] = true;
        s.todo[0] = 0;
        var n: u32 = 1;
        var i: u32 = 0;
        const Visit = struct {
            s: *Graph,
            n: *u32,

            fn each(v: @This(), to: *g.Block) void {
                const at = @backingInt(to.*);
                if (v.s.live[at]) return;
                v.s.live[at] = true;
                v.s.todo[v.n.*] = at;
                v.n.* += 1;
            }
        };
        while (i < n) : (i += 1) try s.edges(&s.blocks[s.todo[i]].terminator, Visit{ .s = s, .n = &n }, Visit.each);
    }

    fn owned(s: *const Graph, l: g.Local) ?usize {
        const i = @backingInt(l);
        return if (i >= s.b.owing) i - s.b.owing else null;
    }

    fn read(s: *Graph, v: anytype) void {
        const V = @TypeOf(v);
        if (V == g.Local) {
            if (s.owned(v)) |i| s.reads[i] += 1;
            return;
        }
        switch (@typeInfo(V)) {
            .@"struct" => |info| if (info.layout == .auto)
                inline for (comptime std.meta.fieldNames(V)) |name| s.read(@field(v, name)),
            .@"union" => switch (v) {
                inline else => |x| s.read(x),
            },
            .optional => if (v) |x| s.read(x),
            else => {},
        }
    }

    fn count(s: *Graph) void {
        @memset(s.reads, 0);
        // A future cell can read a flag that this one only sets.
        for (s.b.session) |slot| s.read(slot.local);
        // Which statement an operand or an index belongs to is not known here, so each counts.
        for (s.b.operands) |op| s.read(op);
        for (s.b.projections) |step| s.read(step);
        for (s.blocks, s.live) |block, keep| {
            if (!keep) continue;
            for (s.b.statements[block.statements.start..][0..block.statements.len]) |stmt| switch (stmt) {
                .assign => |x| {
                    s.read(x.value);
                    if (x.place.path.len != 0) s.read(x.place);
                },
                else => s.read(stmt),
            };
            switch (block.terminator) {
                .call => |x| {
                    s.read(x.callee);
                    if (x.dest.path.len != 0) s.read(x.dest);
                },
                else => |x| s.read(x),
            }
        }
    }

    /// Whether the statement writes a local that nothing reads any more.
    fn dead(s: *const Graph, stmt: g.Statement) bool {
        if (stmt != .assign or stmt.assign.place.path.len != 0) return false;
        return s.reads[s.owned(stmt.assign.place.local) orelse return false] == 0;
    }

    fn empty(s: *const Graph, block: g.BlockInfo) bool {
        for (s.b.statements[block.statements.start..][0..block.statements.len]) |stmt| if (!s.dead(stmt)) return false;
        return true;
    }

    /// Where control does something next after it enters `from`.
    fn end(s: *Graph, from: g.Block) g.Block {
        const i = @backingInt(from);
        if (s.final[i]) |known| return known;
        // A loop that does nothing stays a loop.
        if (s.path[i]) return from;
        s.path[i] = true;
        defer s.path[i] = false;
        const block = s.blocks[i];
        const to = if (block.terminator == .goto and s.empty(block)) s.end(block.terminator.goto) else from;
        s.final[i] = to;
        return to;
    }

    fn unwind(s: *Graph, u: g.Unwind) g.Unwind {
        if (u != .cleanup) return u;
        const to = s.end(u.cleanup);
        const block = s.blocks[@backingInt(to)];
        return if (block.terminator == .unwind_resume and s.empty(block)) .resume_ else .{ .cleanup = to };
    }

    /// Sends every edge to where it leads. Returns whether a switch became a jump.
    fn thread(s: *Graph) !bool {
        @memset(s.final, null);
        var folded = false;
        for (s.blocks, s.live) |*block, keep| {
            if (!keep) continue;
            switch (block.terminator) {
                .goto => |*to| to.* = s.end(to.*),
                .switch_int => |*x| {
                    const targets = s.targets[x.targets.start..][0..x.targets.len];
                    for (targets) |*t| t.block = s.end(t.block);
                    if (x.otherwise) |*to| to.* = s.end(to.*);
                    if (x.value != .copy or x.value.copy.path.len != 0 or s.owned(x.value.copy.local) == null) continue;
                    const to = x.otherwise orelse if (targets.len != 0) targets[0].block else continue;
                    for (targets) |t| {
                        if (t.block != to) break;
                    } else {
                        block.terminator = .{ .goto = to };
                        folded = true;
                    }
                },
                .call => |*x| {
                    if (x.target) |*to| to.* = s.end(to.*);
                    x.unwind = s.unwind(x.unwind);
                },
                inline .assert, .drop => |*x| {
                    x.target = s.end(x.target);
                    x.unwind = s.unwind(x.unwind);
                },
                .tail_call, .return_, .unwind_resume, .unwind_terminate, .unreachable_ => {},
                .yield, .canceled, .false_edge, .false_unwind => return error.InvalidLoweredTerminator,
            }
        }
        return folded;
    }

    /// The blocks that control enters by an edge other than one lone jump, in their old order, each with the
    /// blocks behind it that nothing else enters. Dead blocks and dead statements are left out.
    fn compact(s: *Graph) !void {
        const entries = try s.a.alloc(u32, s.blocks.len);
        @memset(entries, 0);
        // The entry block also has the caller's edge.
        entries[0] = 1;
        var targets: usize = 0;
        // Blocks can share statements, so there can be more than the body has.
        var most: usize = 0;
        for (s.blocks, s.live) |*block, keep| {
            if (keep) {
                most += block.statements.len;
                try s.edges(&block.terminator, entries, enter);
                if (block.terminator == .switch_int) targets += block.terminator.switch_int.targets.len;
            }
        }
        const joined = try s.a.alloc(bool, s.blocks.len);
        @memset(joined, false);
        for (s.blocks, s.live) |block, keep| {
            if (!keep or block.terminator != .goto) continue;
            const to = @backingInt(block.terminator.goto);
            joined[to] = entries[to] == 1 and s.blocks[to].cleanup == block.cleanup;
        }
        // From here on, the new number of each block that is kept.
        var n: u32 = 0;
        for (entries, s.live, joined) |*id, keep, inside| {
            if (keep and !inside) {
                id.* = n;
                n += 1;
            }
        }
        const blocks = try s.a.alloc(g.BlockInfo, n);
        var statements: std.ArrayList(g.Statement) = .empty;
        const located = s.b.statement_origins.len != 0;
        var origins: std.ArrayList(std.meta.Elem(@TypeOf(s.b.statement_origins))) = .empty;
        try statements.ensureTotalCapacityPrecise(s.a, most);
        try origins.ensureTotalCapacityPrecise(s.a, if (located) most else 0);
        var kept: std.ArrayList(g.Target) = try .initCapacity(s.a, targets);
        for (s.live, joined, 0..) |keep, inside, head| {
            if (!keep or inside) continue;
            const start = statements.items.len;
            var at = head;
            while (true) {
                const r = s.blocks[at].statements;
                for (s.b.statements[r.start..][0..r.len], r.start..) |stmt, i| {
                    if (s.dead(stmt)) continue;
                    statements.appendAssumeCapacity(stmt);
                    if (located) origins.appendAssumeCapacity(s.b.statement_origins[i]);
                }
                const last = s.blocks[at].terminator;
                if (last != .goto or !joined[@backingInt(last.goto)]) break;
                at = @backingInt(last.goto);
            }
            // Its origin is the terminator's, which names the place of a panic.
            var out = s.blocks[at];
            out.statements = .{ .start = @intCast(start), .len = @intCast(statements.items.len - start) };
            if (out.terminator == .switch_int) {
                const x = &out.terminator.switch_int;
                const from = s.targets[x.targets.start..][0..x.targets.len];
                x.targets.start = @intCast(kept.items.len);
                kept.appendSliceAssumeCapacity(from);
            }
            blocks[entries[head]] = out;
        }
        s.targets = kept.items;
        for (blocks) |*block| try s.edges(&block.terminator, entries, renumber);
        s.b.blocks = blocks;
        s.blocks = blocks;
        s.b.targets = s.targets;
        s.b.statements = statements.items;
        s.b.statement_origins = origins.items;
    }

    fn enter(entries: []u32, to: *g.Block) void {
        entries[@backingInt(to.*)] += 1;
    }

    fn renumber(ids: []u32, to: *g.Block) void {
        to.* = @fromBackingInt(ids[@backingInt(to.*)]);
    }

    fn edges(s: *Graph, t: *g.Terminator, state: anytype, comptime each: fn (@TypeOf(state), *g.Block) void) !void {
        switch (t.*) {
            .goto => |*to| each(state, to),
            .switch_int => |*x| {
                for (s.targets[x.targets.start..][0..x.targets.len]) |*to| each(state, &to.block);
                if (x.otherwise) |*to| each(state, to);
            },
            .call => |*x| {
                if (x.target) |*to| each(state, to);
                if (x.unwind == .cleanup) each(state, &x.unwind.cleanup);
            },
            inline .assert, .drop => |*x| {
                each(state, &x.target);
                if (x.unwind == .cleanup) each(state, &x.unwind.cleanup);
            },
            .tail_call, .return_, .unwind_resume, .unwind_terminate, .unreachable_ => {},
            .yield, .canceled, .false_edge, .false_unwind => return error.InvalidLoweredTerminator,
        }
    }
};
