//! What each local in memory holds, and who still needs it, at every point of a graph.
//!
//! A place in memory matters at a point if its local may hold a value that something later reads, or if its address may
//! still be used. `handover.zig` asks this of the places that a call gets, and `frame.zig` of two locals for one place.
const std = @import("std");
const g = @import("../flow/graph.zig");
const flow = @import("../flow/visit.zig");
const ty = @import("../types/ty.zig");
const records = @import("records.zig");
const values = @import("values.zig");
const A = std.mem.Allocator;
const Bits = std.DynamicBitSetUnmanaged;

pub const Mask = Bits.MaskInt;
const ArrayList = std.ArrayList;
const math = std.math;
pub const width = @bitSizeOf(Mask);
pub const none = math.maxInt(u32);

/// More elements of state than this cost more than the copies that they save.
const most = 1 << 19;

/// What happened before one point, on some way there.
pub const Facts = struct {
    /// The local holds a value, or a part of one.
    held: Mask = 0,
    /// A pointer to it was made since its storage began.
    raw: Mask = 0,
    /// A reference to it was made. The borrow check proves that nobody uses one once the value moved away or ended.
    loaned: Mask = 0,

    const everything: Facts = .{ .held = math.maxInt(Mask), .raw = math.maxInt(Mask), .loaned = math.maxInt(Mask) };

    pub fn either(x: Facts, y: Facts) Facts {
        return .{ .held = x.held | y.held, .raw = x.raw | y.raw, .loaned = x.loaned | y.loaned };
    }

    pub fn both(x: Facts, y: Facts) Facts {
        return .{ .held = x.held & y.held, .raw = x.raw & y.raw, .loaned = x.loaned & y.loaned };
    }

    /// The places whose bytes must stay as they are, if `needed` are the values that something later reads.
    pub fn occupied(x: Facts, needed: Mask) Mask {
        return x.held & needed | x.raw | x.loaned;
    }
};

/// Where a place is, for those who keep one bit for each local.
pub const Name = struct {
    i: u32,

    pub fn word(n: Name) usize {
        return n.i / width;
    }

    pub fn bit(n: Name) Mask {
        return @as(Mask, 1) << @intCast(n.i % width);
    }

    pub fn in(n: Name, row: []const Mask) bool {
        return row[n.word()] & n.bit() != 0;
    }
};

pub const Lives = struct {
    arena: std.heap.ArenaAllocator,
    b: *const g.Body,
    /// By local, its number among those in memory, or `none`.
    names: []u32,
    /// By number.
    locals: []u32,
    /// Elements of a row.
    n: usize,
    /// One row for each block. `before`: the facts where it starts. `after`: what the ways out of it need, but for the
    /// result of its call, which the normal way gets from the call.
    before: []Facts,
    after: []Mask,

    pub fn deinit(l: *Lives) void {
        l.arena.deinit();
    }

    pub fn name(l: *const Lives, local: g.Local) ?Name {
        const i = l.names[@backingInt(local)];
        return if (i == none) null else .{ .i = i };
    }

    pub fn row(l: *const Lives, all: anytype, block: usize) @TypeOf(all) {
        return all[block * l.n ..][0..l.n];
    }

    /// Whether a place starts in a local but goes on behind a pointer in it, so that only the pointer is read.
    pub fn leaves(l: *const Lives, p: g.Place) bool {
        for (l.b.projection(p)) |step| if (step == .deref) return true;
        return false;
    }

    /// The facts after the statements of `block`, where its terminator starts.
    pub fn atEnd(l: *const Lives, block: usize, out: []Facts) !void {
        @memcpy(out, l.row(l.before, block));
        const s = l.b.blocks[block].statements;
        for (l.b.statements[s.start..][0..s.len]) |st| try flow.visit(l.b, st, Forward{ .l = l, .row = out });
    }
};

/// Takes the facts over one node.
pub const Forward = struct {
    l: *const Lives,
    row: []Facts,

    pub fn at(w: Forward, p: g.Place, how: flow.How) !void {
        const n = w.l.name(p.local) orelse return;
        if (w.l.leaves(p)) return;
        const facts = &w.row[n.word()];
        switch (how) {
            .write, .set => facts.held |= n.bit(),
            .borrow => facts.loaned |= n.bit(),
            .raw => facts.raw |= n.bit(),
            .move, .drop => if (p.path.len == 0) {
                facts.held &= ~n.bit();
                facts.loaned &= ~n.bit();
            },
            .live, .dead => {
                facts.held &= ~n.bit();
                facts.raw &= ~n.bit();
                facts.loaned &= ~n.bit();
            },
            // The result is there only on the way of a normal return: `Solver.follow` adds it.
            .result, .copy, .tag, .index => {},
        }
    }
};

/// What one node does to the need for a value, seen from behind: first the ends, then the reads.
const Backward = struct {
    l: *const Lives,
    row: []Mask,
    reads: bool,

    pub fn over(l: *const Lives, node: anytype, row: []Mask) !void {
        try flow.visit(l.b, node, Backward{ .l = l, .row = row, .reads = false });
        try flow.visit(l.b, node, Backward{ .l = l, .row = row, .reads = true });
        // What the function returns is in its first local.
        if (@TypeOf(node) == g.Terminator and node == .return_) {
            if (l.name(.ret)) |n| {
                row[n.word()] |= n.bit();
            }
        }
    }

    pub fn at(w: Backward, p: g.Place, how: flow.How) !void {
        const n = w.l.name(p.local) orelse return;
        const read = w.l.leaves(p) or switch (how) {
            .copy, .move, .borrow, .raw, .tag, .drop, .index => true,
            // The rest of the local stays needed if something needs it.
            .write, .set, .result, .live, .dead => false,
        };
        if (read != w.reads) return;
        if (read) {
            w.row[n.word()] |= n.bit();
        } else switch (how) {
            .write => if (p.path.len == 0) {
                w.row[n.word()] &= ~n.bit();
            },
            .live, .dead => w.row[n.word()] &= ~n.bit(),
            else => {},
        }
    }
};

/// Goes through one block from its end to its start, with the state after each node.
pub const Reverse = struct {
    l: *const Lives,
    a: A,
    facts: []Facts,
    needed: []Mask,
    /// The facts that a node changed, in order: `marks` says where each node starts.
    log: ArrayList(struct { word: u32, old: Facts }) = .empty,
    marks: ArrayList(u32) = .empty,

    pub fn init(l: *const Lives, a: A) !Reverse {
        return .{ .l = l, .a = a, .facts = try a.alloc(Facts, l.n), .needed = try a.alloc(Mask, l.n) };
    }

    pub fn start(r: *Reverse, block: usize) !void {
        r.log.clearRetainingCapacity();
        r.marks.clearRetainingCapacity();
        @memcpy(r.facts, r.l.row(r.l.before, block));
        @memcpy(r.needed, r.l.row(r.l.after, block));
        const b = r.l.b.blocks[block];
        for (r.l.b.statements[b.statements.start..][0..b.statements.len]) |st| try r.enter(st);
        try r.enter(b.terminator);
    }

    fn enter(r: *Reverse, node: anytype) !void {
        try r.marks.append(r.a, @intCast(r.log.items.len));
        try flow.visit(r.l.b, node, Logged{ .r = r });
    }

    const Logged = struct {
        r: *Reverse,

        pub fn at(w: Logged, p: g.Place, how: flow.How) !void {
            const n = w.r.l.name(p.local) orelse return;
            try w.r.log.append(w.r.a, .{ .word = @intCast(n.word()), .old = w.r.facts[n.word()] });
            try (Forward{ .l = w.r.l, .row = w.r.facts }).at(p, how);
        }
    };

    /// Goes back over `node`, the last one that is not yet undone.
    pub fn undo(r: *Reverse, node: anytype) !void {
        try Backward.over(r.l, node, r.needed);
        const mark = r.marks.pop().?;
        while (r.log.items.len > mark) {
            const x = r.log.pop().?;
            r.facts[x.word] = x.old;
        }
    }
};

const Solver = struct {
    l: *Lives,
    /// What a block does to any state: what holds after it even if nothing did before, and all that can.
    gives: []Facts,
    keeps: []Facts,
    asks: []Mask,
    passes: []Mask,
    /// What each block needs where it starts.
    needs: []Mask,
    seen: Bits,
    queued: Bits,
    todo: ArrayList(u32),
    /// The blocks before block `i` are `sources[starts[i]..starts[i + 1]]`.
    starts: []u32,
    sources: []u32,
    out: []Facts,
    from: u32 = 0,

    fn init(a: A, l: *Lives) !Solver {
        const blocks = l.b.blocks.len;
        const size = l.n * blocks;
        var s: Solver = .{
            .l = l,
            .gives = try a.alloc(Facts, size),
            .keeps = try a.alloc(Facts, size),
            .asks = try a.alloc(Mask, size),
            .passes = try a.alloc(Mask, size),
            .needs = try a.alloc(Mask, size),
            .seen = try .initEmpty(a, blocks),
            .queued = try .initEmpty(a, blocks),
            .todo = try .initCapacity(a, blocks),
            .starts = try a.alloc(u32, blocks + 2),
            .sources = &.{},
            .out = try a.alloc(Facts, l.n),
        };
        for (0..blocks) |i| try s.summarize(i);
        @memset(s.needs, 0);
        @memset(s.starts, 0);
        for (l.b.blocks) |block| try flow.successors(l.b.targets, block.terminator, &s, count);
        for (s.starts[1..], 1..) |*x, i| x.* += s.starts[i - 1];
        s.sources = try a.alloc(u32, s.starts[blocks + 1]);
        // Filling moves each start to the next one's, so `starts` is one place ahead until then.
        for (l.b.blocks, 0..) |block, i| {
            s.from = @intCast(i);
            try flow.successors(l.b.targets, block.terminator, &s, source);
        }
        return s;
    }

    fn count(s: *Solver, to: g.Block) A.Error!void {
        s.starts[@backingInt(to) + 2] += 1;
    }

    fn source(s: *Solver, to: g.Block) A.Error!void {
        const at = &s.starts[@backingInt(to) + 1];
        s.sources[at.*] = s.from;
        at.* += 1;
    }

    fn summarize(s: *Solver, i: usize) !void {
        const l = s.l;
        const block = l.b.blocks[i];
        const statements = l.b.statements[block.statements.start..][0..block.statements.len];
        for ([_][]Facts{ l.row(s.gives, i), l.row(s.keeps, i) }, [_]Facts{ .{}, .everything }) |to, start| {
            @memset(to, start);
            for (statements) |st| try flow.visit(l.b, st, Forward{ .l = l, .row = to });
            try flow.visit(l.b, block.terminator, Forward{ .l = l, .row = to });
        }
        for ([_][]Mask{ l.row(s.asks, i), l.row(s.passes, i) }, [_]Mask{ 0, math.maxInt(Mask) }) |to, start| {
            @memset(to, start);
            try Backward.over(l, block.terminator, to);
            var k = statements.len;
            while (k != 0) {
                k -= 1;
                try Backward.over(l, statements[k], to);
            }
        }
    }

    fn push(s: *Solver, i: u32) void {
        if (s.queued.isSet(i)) return;
        s.queued.set(i);
        s.todo.appendAssumeCapacity(i);
    }

    fn pop(s: *Solver) ?u32 {
        const i = s.todo.pop() orelse return null;
        s.queued.unset(i);
        return i;
    }

    /// The local that the call at the end of `block` gives a value on the way to `to`.
    fn made(s: *const Solver, block: usize, to: g.Block) ?Name {
        const t = s.l.b.blocks[block].terminator;
        if (t != .call or t.call.target != to or s.l.leaves(t.call.dest)) return null;
        return s.l.name(t.call.dest.local);
    }

    fn follow(s: *Solver, to: g.Block) A.Error!void {
        const i = @backingInt(to);
        const n = s.made(s.from, to);
        var changed = !s.seen.isSet(i);
        s.seen.set(i);
        for (s.l.row(s.l.before, i), s.out, 0..) |*old, new, k| {
            var facts = old.either(new);
            if (n) |x| {
                if (x.word() == k) {
                    facts.held |= x.bit();
                }
            }
            changed = changed or !std.meta.eql(facts, old.*);
            old.* = facts;
        }
        if (changed) s.push(i);
    }

    /// Facts are only ever added to a row, so both ways end after at most one round for each fact.
    fn forward(s: *Solver) !void {
        const l = s.l;
        s.seen.set(0);
        s.push(0);
        while (s.pop()) |i| {
            s.from = i;
            for (s.out, l.row(l.before, i), l.row(s.gives, i), l.row(s.keeps, i)) |*to, in, gives, keeps| {
                to.* = in.both(keeps).either(gives);
            }
            try flow.successors(l.b.targets, l.b.blocks[i].terminator, s, follow);
        }
    }

    fn need(s: *Solver, to: g.Block) A.Error!void {
        const n = s.made(s.from, to);
        const whole = n != null and s.l.b.blocks[s.from].terminator.call.dest.path.len == 0;
        for (s.l.row(s.l.after, s.from), s.l.row(s.needs, @backingInt(to)), 0..) |*after, needs, k| {
            after.* |= if (whole and n.?.word() == k) needs & ~n.?.bit() else needs;
        }
    }

    fn backward(s: *Solver) !void {
        const l = s.l;
        for (0..l.b.blocks.len) |i| s.push(@intCast(i));
        while (s.pop()) |i| {
            s.from = i;
            try flow.successors(l.b.targets, l.b.blocks[i].terminator, s, need);
            var changed = false;
            for (l.row(s.needs, i), l.row(l.after, i), l.row(s.asks, i), l.row(
                s.passes,
                i,
            )) |*needs, after, asks, passes| {
                const new = after & passes | asks;
                changed = changed or new != needs.*;
                needs.* = new;
            }
            if (changed) for (s.sources[s.starts[i]..s.starts[i + 1]]) |p| s.push(p);
        }
    }
};

/// Null if no local is in memory, or if this would take too long: then every value keeps a place of its own.
pub fn of(a: A, ts: ty.Types, known: ?*const records.Table, b: *const g.Body) !?Lives {
    var arena = std.heap.ArenaAllocator.init(a);
    errdefer arena.deinit();
    const s = arena.allocator();
    const names = try s.alloc(u32, b.locals.len);
    var locals: ArrayList(u32) = .empty;
    for (b.locals, names, 0..) |local, *name, i| {
        name.* = none;
        if (!try values.inMemory(ts, known, local.ty)) continue;
        name.* = @intCast(locals.items.len);
        try locals.append(s, @intCast(i));
    }
    const n = math.divCeil(usize, locals.items.len, width) catch unreachable;
    if (n == 0 or n > most / b.blocks.len) {
        arena.deinit();
        return null;
    }
    const before = try s.alloc(Facts, n * b.blocks.len);
    const after = try s.alloc(Mask, n * b.blocks.len);
    @memset(before, .{});
    @memset(after, 0);
    var l: Lives = .{
        .arena = undefined,
        .b = b,
        .names = names,
        .locals = locals.items,
        .n = n,
        .before = before,
        .after = after,
    };
    // The caller made the arguments.
    for (1..b.args + 1) |i| {
        if (l.name(@fromBackingInt(@as(u32, @intCast(i))))) |x| {
            before[x.word()].held |= x.bit();
        }
    }
    var solver = try Solver.init(s, &l);
    try solver.forward();
    try solver.backward();
    l.arena = arena;
    return l;
}
