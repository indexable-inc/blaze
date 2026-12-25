//! Which locals in memory share one place.
//!
//! `_2 = move _1` needs no copy if both have the same place, and two locals that are never needed at once need no
//! two places. Two locals conflict if one gets written while the other still matters, so it is enough to look at the
//! nodes that write. `lives.zig` says what matters.
const std = @import("std");
const g = @import("../flow/graph.zig");
const flow = @import("../flow/visit.zig");
const lives = @import("lives.zig");
const lower = @import("lower.zig");
const ty = @import("../types/ty.zig");
const values = @import("values.zig");
const Lives = lives.Lives;
const Mask = lives.Mask;
const A = std.mem.Allocator;
const testing = std.testing;

/// More elements than this cost more than the copies that they save.
const most = 1 << 20;
/// How many places of one size a local is compared with.
const tries = 8;

/// The locals that one node reads and those that it writes.
const Node = struct {
    l: *const Lives,
    a: A,
    reads: std.ArrayList(lives.Name) = .empty,
    writes: std.ArrayList(lives.Name) = .empty,

    pub fn at(s: *Node, p: g.Place, how: flow.How) !void {
        const n = s.l.name(p.local) orelse return;
        const writes = !s.l.leaves(p) and switch (how) {
            // Whoever gets the address may write.
            .write, .set, .result, .borrow, .raw => true,
            .copy, .move, .tag, .drop, .index, .live, .dead => false,
        };
        try (if (writes) &s.writes else &s.reads).append(s.a, n);
    }
};

/// The two locals of `_2 = move _1`, which does nothing if they share a place.
fn whole(l: *const Lives, st: g.Statement) ?[2]lives.Name {
    if (st != .assign or st.assign.place.path.len != 0 or st.assign.value != .use) return null;
    const from = switch (st.assign.value.use) {
        .copy, .move => |p| p,
        .constant => return null,
    };
    if (from.path.len != 0) return null;
    return .{ l.name(st.assign.place.local) orelse return null, l.name(from.local) orelse return null };
}

const Conflicts = struct {
    l: *const Lives,
    a: A,
    /// Whether two names conflict: `rows` has a row for each of them.
    rows: []Mask,
    /// By name, the one with the lowest number that has the same place. The first locals are the result and the
    /// arguments, whose places come from outside.
    roots: []u32,

    fn row(c: *const Conflicts, n: lives.Name) []Mask {
        return c.l.row(c.rows, n.i);
    }

    fn add(c: *Conflicts, x: lives.Name, y: lives.Name) void {
        if (x.i == y.i) return;
        c.row(x)[y.word()] |= y.bit();
        c.row(y)[x.word()] |= x.bit();
    }

    fn root(c: *const Conflicts, n: lives.Name) lives.Name {
        return .{ .i = c.roots[n.i] };
    }

    fn node(c: *Conflicts, at: anytype, state: *const lives.Reverse) !void {
        var n: Node = .{ .l = c.l, .a = c.a };
        try flow.visit(c.l.b, at, &n);
        const same = if (@TypeOf(at) == g.Statement) whole(c.l, at) else null;
        for (n.writes.items) |x| {
            for (state.facts, state.needed, 0..) |facts, needed, k| {
                var others = facts.occupied(needed);
                while (others != 0) : (others &= others - 1) {
                    c.add(x, .{ .i = @intCast(k * lives.width + @ctz(others)) });
                }
            }
            for (n.writes.items) |y| c.add(x, y);
            if (same == null) for (n.reads.items) |y| c.add(x, y);
        }
    }

    fn collect(c: *Conflicts) !void {
        const b = c.l.b;
        // All of them are there at the entry, before any node writes.
        for (0..b.args + 1) |i| {
            for (0..i) |j| {
                const x = c.l.name(@fromBackingInt(@as(u32, @intCast(i)))) orelse continue;
                c.add(x, c.l.name(@fromBackingInt(@as(u32, @intCast(j)))) orelse continue);
            }
        }
        var state = try lives.Reverse.init(c.l, c.a);
        for (b.blocks, 0..) |block, i| {
            try state.start(i);
            try c.node(block.terminator, &state);
            try state.undo(block.terminator);
            var k = block.statements.len;
            while (k != 0) {
                k -= 1;
                const st = b.statements[block.statements.start + k];
                try c.node(st, &state);
                try state.undo(st);
            }
        }
    }

    fn join(c: *Conflicts, one: lives.Name, other: lives.Name) bool {
        const x = c.root(one);
        const y = c.root(other);
        if (x.i == y.i) return true;
        if (y.in(c.row(x))) return false;
        const to, const from = if (x.i < y.i) .{ x, y } else .{ y, x };
        for (c.row(from), 0..) |mask, k| {
            var others = mask;
            while (others != 0) : (others &= others - 1) c.add(to, .{ .i = @intCast(k * lives.width + @ctz(others)) });
        }
        for (c.roots) |*r| {
            if (r.* == from.i) {
                r.* = to.i;
            }
        }
        return true;
    }
};

/// The names whose address goes elsewhere. The optimizer follows the bytes of any other place, and would lose that if
/// such a one lay in it as well.
fn shown(l: *const Lives, out: []Mask) !void {
    const Sink = struct {
        l: *const Lives,
        out: []Mask,
        call: bool = false,

        pub fn at(s: @This(), p: g.Place, how: flow.How) !void {
            const n = s.l.name(p.local) orelse return;
            if (!s.l.leaves(p) and (s.call or how == .borrow or how == .raw)) s.out[n.word()] |= n.bit();
        }
    };
    for (l.b.statements) |st| try flow.visit(l.b, st, Sink{ .l = l, .out = out });
    for (l.b.blocks) |block| try flow.visit(l.b, block.terminator, Sink{ .l = l, .out = out, .call = true });
}

/// Gives a local the place of an earlier one of its type that no longer matters.
fn reuse(c: *Conflicts) !void {
    const out = try c.a.alloc(Mask, c.l.n);
    @memset(out, 0);
    try shown(c.l, out);
    for (c.roots, 0..) |r, i| {
        const n: lives.Name = .{ .i = @intCast(i) };
        if (n.in(out)) out[c.root(n).word()] |= (lives.Name{ .i = r }).bit();
    }
    var places: std.AutoHashMapUnmanaged(ty.Ty, [tries]u32) = .empty;
    for (0..c.roots.len) |i| {
        const n: lives.Name = .{ .i = @intCast(i) };
        const local = c.l.locals[i];
        if (c.root(n).i != i or n.in(out) or local <= c.l.b.args) continue;
        const entry = try places.getOrPut(c.a, c.l.b.locals[local].ty);
        if (!entry.found_existing) entry.value_ptr.* = @splat(lives.none);
        for (entry.value_ptr) |*place| {
            if (place.* == lives.none) place.* = @intCast(i);
            if (c.join(.{ .i = place.* }, n)) break;
        }
    }
}

/// By local, the one whose place it has. Null: each has its own.
pub fn plan(a: A, ts: ty.Types, known: ?*const @import("records.zig").Table, l: *const Lives) !?[]u32 {
    const count = l.locals.len;
    if (l.n > most / count) return null;
    var arena = std.heap.ArenaAllocator.init(a);
    defer arena.deinit();
    const s = arena.allocator();
    var c: Conflicts = .{ .l = l, .a = s, .rows = try s.alloc(Mask, l.n * count), .roots = try s.alloc(u32, count) };
    @memset(c.rows, 0);
    for (c.roots, 0..) |*r, i| r.* = @intCast(i);
    try c.collect();
    for (l.b.statements) |st| {
        if (whole(l, st)) |pair| {
            const x, const y = pair;
            const from = try values.layoutOf(ts, known, l.b.locals[l.locals[x.i]].ty);
            if (std.meta.eql(from, try values.layoutOf(ts, known, l.b.locals[l.locals[y.i]].ty))) _ = c.join(x, y);
        }
    }
    try reuse(&c);
    const out = try a.alloc(u32, l.b.locals.len);
    for (out, 0..) |*r, i| r.* = if (l.names[i] == lives.none) @intCast(i) else l.locals[c.roots[l.names[i]]];
    return out;
}

test "rust.code reuse an aggregate home only after its last access and storage death" {
    const native = @import("native_test.zig");
    const t = testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const global = try a.create(ty.Global);
    try global.init(a);
    defer global.deinit();
    const ts: ty.Types = .{ .global = global };
    const len = try ts.make(.{ .ct_int = .{ .ty = .usize, .w0 = 2, .w1 = 0, .w2 = 0, .w3 = 0 } });
    const elem = ty.Ty.prim(.u64);
    const arr = try ts.make(.{ .array = .{ .elem = elem, .len = len } });
    var b = try native.parse(a, "2 u64 u64 u64 u64 u64 u64; 5 copy 3; 0 add 5 4; ret");
    const locals = try a.dupe(g.LocalInfo, b.locals);
    b.locals = locals;
    locals[3].ty = arr;
    locals[4].ty = arr;
    const x: g.Local = @fromBackingInt(3);
    const y: g.Local = @fromBackingInt(4);
    b.projections = &.{.{ .constant_index = .{ .min_len = 2, .offset = 1, .from_end = false } }};
    const one: g.Operand = .{ .copy = .of(@fromBackingInt(1)) };
    const two: g.Operand = .{ .copy = .of(@fromBackingInt(2)) };
    b.operands = &.{ one, one, two, two };
    var stmts = [_]g.Statement{
        .{ .storage_live = x },
        .{ .assign = .{
            .place = .of(x),
            .value = .{ .aggregate = .{ .kind = .{ .array = elem }, .fields = .{ .len = 2 } } },
        } },
        b.statements[0],
        .{ .storage_dead = x },
        .{ .storage_live = y },
        .{ .assign = .{
            .place = .of(y),
            .value = .{ .aggregate = .{ .kind = .{ .array = elem }, .fields = .{ .start = 2, .len = 2 } } },
        } },
        b.statements[1],
        .{ .storage_dead = y },
    };
    stmts[2].assign.value.use.copy.path.len = 1;
    stmts[6].assign.value.binary.rhs.copy.path.len = 1;
    b.statements = &stmts;
    var block = b.blocks[0];
    block.statements.len = stmts.len;
    b.blocks = (&block)[0..1];
    const origins: [stmts.len]@import("../body/hir.zig").Origin = @splat(block.origin);
    b.statement_origins = &origins;
    for ([_]usize{ 1, 2 }) |expected| {
        var f = try lower.lower(t.allocator, ts, &b);
        defer f.deinit(t.allocator);
        var count: usize = 0;
        for (f.insts.items(.op)) |op| {
            if (op == .stack_alloc) {
                count += 1;
            }
        }
        try t.expectEqual(expected, count);
        try native.runSome(ts, &b, false, 16);
        // Initialize y before reading x. Coalescing now would return y + y.
        std.mem.swap(g.Statement, &stmts[2], &stmts[4]);
        std.mem.swap(g.Statement, &stmts[3], &stmts[5]);
    }
}

test "rust.code frame two locals share a place unless one is written while the other matters" {
    const native = @import("native_test.zig");
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const global = try a.create(ty.Global);
    try global.init(a);
    defer global.deinit();
    const ts: ty.Types = .{ .global = global };
    const len = try ts.make(.{ .ct_int = .{ .ty = .usize, .w0 = 3, .w1 = 0, .w2 = 0, .w3 = 0 } });
    const arr = try ts.make(.{ .array = .{ .elem = .prim(.u64), .len = len } });
    const Do = struct {
        fn live(l: u32) g.Statement {
            return .{ .storage_live = @fromBackingInt(l) };
        }

        fn dead(l: u32) g.Statement {
            return .{ .storage_dead = @fromBackingInt(l) };
        }

        fn write(l: u32) g.Statement {
            return .{ .assign = .{
                .place = at(l),
                .value = .{ .repeat = .{ .value = .{ .copy = at(1) }, .len = undefined } },
            } };
        }

        fn read(l: u32) g.Statement {
            return .{ .assign = .{ .place = at(2), .value = .{ .discriminant = at(l) } } };
        }

        fn copy(to: u32, from: u32) g.Statement {
            return .{ .assign = .{ .place = at(to), .value = .{ .use = .{ .copy = at(from) } } } };
        }

        fn move(to: u32, from: u32) g.Statement {
            return .{ .assign = .{ .place = at(to), .value = .{ .use = .{ .move = at(from) } } } };
        }

        fn lend(l: u32, raw: bool) g.Statement {
            return .{ .assign = .{
                .place = at(2),
                .value = if (raw)
                    .{ .raw_ref = .{ .mutability = .mut, .place = at(l) } }
                else
                    .{ .ref = .{ .kind = .shared, .region = undefined, .place = at(l) } },
            } };
        }

        fn at(l: u32) g.Place {
            return .of(@fromBackingInt(l));
        }
    };
    const Row = struct { bool, []const g.Statement, []const g.Statement };
    // Locals 3 and 4 are arrays. The second block follows the first and itself.
    for ([_]Row{
        .{
            true,
            &.{ Do.live(3), Do.write(3), Do.read(3), Do.dead(3) },
            &.{ Do.live(4), Do.write(4), Do.read(4), Do.dead(4) },
        },
        // Without marks, what counts is the last read.
        .{ true, &.{ Do.write(3), Do.read(3) }, &.{ Do.write(4), Do.read(4) } },
        .{ false, &.{ Do.write(3), Do.write(4), Do.read(3) }, &.{Do.read(4)} },
        // The way back needs the first one again.
        .{ false, &.{Do.write(3)}, &.{ Do.read(3), Do.write(4), Do.read(4) } },
        .{ true, &.{ Do.write(3), Do.move(4, 3) }, &.{Do.read(4)} },
        .{ true, &.{ Do.write(3), Do.copy(4, 3) }, &.{Do.read(4)} },
        .{ false, &.{ Do.write(3), Do.copy(4, 3), Do.write(4), Do.read(3) }, &.{Do.read(4)} },
        // One of them changes after the copy.
        .{ false, &.{ Do.write(3), Do.copy(4, 3), Do.write(3), Do.read(3) }, &.{Do.read(4)} },
        // A reference ends when the value moves, a pointer does not.
        .{ true, &.{ Do.write(3), Do.lend(3, false), Do.move(4, 3) }, &.{Do.read(4)} },
        .{ false, &.{ Do.write(3), Do.lend(3, true), Do.move(4, 3) }, &.{Do.read(4)} },
        .{ false, &.{ Do.write(3), Do.lend(3, false), Do.copy(4, 3) }, &.{Do.read(4)} },
        // They could, but `shown` keeps a place whose address went elsewhere for its local alone.
        .{ false, &.{ Do.live(3), Do.write(3), Do.lend(3, true), Do.dead(3), Do.write(4) }, &.{Do.read(4)} },
        // A write that nobody reads still destroys what is there.
        .{ false, &.{ Do.write(3), Do.write(4) }, &.{Do.read(3)} },
    }, 0..) |row, i| {
        errdefer std.debug.print("row {d}\n", .{i});
        var b = try native.parse(a, "1 u64 u64 u64 u64 u64 u64; goto 1; switch 2 2 1 0; ret");
        const locals = try a.dupe(g.LocalInfo, b.locals);
        b.locals = locals;
        for (locals[3..6]) |*l| l.ty = arr;
        b.statements = try std.mem.concat(a, g.Statement, &.{ row[1], row[2] });
        const blocks = try a.dupe(g.BlockInfo, b.blocks);
        b.blocks = blocks;
        const targets = try a.dupe(g.Target, b.targets);
        b.targets = targets;
        for (targets) |*x| x.block = @fromBackingInt(1);
        blocks[0].statements = .{ .start = 0, .len = @intCast(row[1].len) };
        blocks[1].statements = .{ .start = @intCast(row[1].len), .len = @intCast(row[2].len) };
        var l = (try lives.of(testing.allocator, ts, null, &b)).?;
        defer l.deinit();
        const roots = (try plan(testing.allocator, ts, null, &l)).?;
        defer testing.allocator.free(roots);
        try testing.expectEqual(row[0], roots[4] == 3);
    }
}
