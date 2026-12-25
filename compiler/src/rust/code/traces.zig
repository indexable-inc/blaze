//! The decoded steps of a body, joined over the blocks that can only follow each other, without the steps that nothing
//! can tell from not running: copies of a number that is only read, and lives of registers that begin with a write and
//! end after a read. What a frame reads, and every fault, stays the same.
const std = @import("std");
const graph = @import("../flow/graph.zig");
const numbers = @import("numbers.zig");
const A = std.mem.Allocator;
const Numbers = numbers.Numbers;
const Step = numbers.Step;
const End = numbers.End;
const Held = numbers.Held;
const ArrayList = std.ArrayList;

/// What runs when a jump reaches a block.
pub const Trace = struct {
    /// In `Numbers.steps`.
    steps: graph.Range,
    end: End,
    /// The last of the blocks joined here, whose terminator `end` is.
    tail: graph.Block,
};

const none = std.math.maxInt(u32);
const many = none - 1;

/// Null for a block that no jump reaches, and for one whose statements the body does not have.
pub fn build(
    a: A,
    n: *const Numbers,
    body: *const graph.Body,
    steps: []const Step,
    ends: []End,
) A.Error!struct { steps: []Step, traces: []?Trace } {
    var b: Builder = .{
        .n = n,
        .body = body,
        .raw = steps,
        .ends = ends,
        .traces = try a.alloc(?Trace, body.blocks.len),
        .registers = &.{},
    };
    errdefer a.free(b.traces);
    var arena: std.heap.ArenaAllocator = .init(a);
    defer arena.deinit();
    b.a = arena.allocator();
    b.registers = try b.a.alloc(Register, n.count);
    @memset(b.registers, .{});
    try b.join();
    b.surveying = true;
    try b.all();
    const home = n.home(.ret);
    if (home == .register) b.registers[home.register].home = many;
    b.surveying = false;
    for ([_]bool{ false, true }) |plain| {
        b.plain = plain;
        b.unordered = false;
        try b.all();
        if (!b.unordered) break;
    }
    const out = try a.dupe(Step, b.out.items);
    return .{ .steps = out, .traces = b.traces };
}

/// Where a register is read.
const Site = union(enum) {
    source: *numbers.Quick.Source,
    arg: *numbers.Arg,
    held: *Held,

    fn get(s: Site) *Held {
        return switch (s) {
            .source => |x| &x.held,
            .arg => |x| &x.held,
            .held => |x| x,
        };
    }
};
const Register = struct {
    /// The only trace that names it, but for the start and the end of its life, or `many`.
    home: u32 = none,
    first: enum { unseen, live, write, read } = .unseen,

    /// The trace that the rest is about.
    trace: u32 = none,
    /// Goes up when the bits may change.
    version: u32 = 0,
    /// What happened last, if the next step may still change how.
    last: union(enum) { unseen, live: u32, read: *Held } = .unseen,
    /// Read by a move since the last write.
    taken: bool = false,
    /// The step that copied it last, and the versions that a copy and a second one took.
    lent: u32 = 0,
    lent_version: u32 = 0,
    shared_version: u32 = 0,
    /// Dead, without a step that says so.
    gone: bool = false,
    /// The copy that wrote it, a step of the trace.
    copy: ?u32 = null,
    from: numbers.Quick.Source = undefined,
    from_version: u32 = 0,
    /// The copy read `from` itself, and not another copy of it.
    own: bool = true,
    /// Something reads the copy that cannot read `from`.
    needed: bool = false,
    moved: bool = false,
    /// In `Builder.reads`, the last one first.
    reads: u32 = none,
};

const Builder = struct {
    a: A = undefined,
    n: *const Numbers,
    body: *const graph.Body,
    raw: []const Step,
    ends: []const End,
    traces: []?Trace,
    /// The block that each one runs into, in the same trace.
    after: []u32 = &.{},
    registers: []Register,
    out: ArrayList(Step) = .empty,
    reads: ArrayList(struct { site: Site, step: u32, next: u32 }) = .empty,
    copies: ArrayList(u32) = .empty,
    now: u32 = 0,
    /// Past the steps of the trace, at its end.
    ending: bool = false,
    surveying: bool = false,
    /// Leaves every copy, and each end of a life that no read can take over.
    plain: bool = false,
    /// A register is used after its life, which only `plain` reports as the body does.
    unordered: bool = false,

    fn range(b: *const Builder, i: u32) ?graph.Range {
        const r = b.body.blocks[i].statements;
        return if (r.start > b.raw.len or r.len > b.raw.len - r.start) null else r;
    }

    /// The jumps that the evaluator takes: it refuses to unwind.
    fn next(b: *const Builder, i: u32, k: usize) ?graph.Block {
        return switch (b.ends[i]) {
            .goto => |to| if (k == 0) to else null,
            .check => |x| if (k == 0) x.target else null,
            .pick => |x| if (k < x.targets.len) x.targets[k].block else if (k == x.targets.len) x.otherwise else null,
            .other => switch (b.body.blocks[i].terminator) {
                .call => |x| if (k == 0) x.target else null,
                .assert => |x| if (k == 0) x.target else null,
                .drop => |x| if (k == 0) x.target else null,
                .switch_int => |x| if (x.targets.start > b.body.targets.len or
                    x.targets.len > b.body.targets.len - x.targets.start)
                    null
                else if (k < x.targets.len)
                    b.body.targets[x.targets.start + k].block
                else if (k == x.targets.len)
                    x.otherwise
                else
                    null,
                .goto,
                .return_,
                .unwind_resume,
                .unwind_terminate,
                .unreachable_,
                .canceled,
                .tail_call,
                .yield,
                .false_edge,
                .false_unwind,
                => null,
            },
        };
    }

    fn join(b: *Builder) A.Error!void {
        const count: u32 = @intCast(b.body.blocks.len);
        @memset(b.traces, null);
        b.after = try b.a.alloc(u32, count);
        @memset(b.after, none);
        if (count == 0) return;
        const ways = try b.a.alloc(u32, count);
        @memset(ways, 0);
        ways[0] = 2;
        var work: ArrayList(u32) = .empty;
        var reached: ArrayList(u32) = .empty;
        try work.append(b.a, 0);
        while (work.pop()) |i| {
            try reached.append(b.a, i);
            var k: usize = 0;
            while (b.next(i, k)) |to| : (k += 1) {
                const t = @backingInt(to);
                if (t >= count) continue;
                ways[t] += 1;
                if (ways[t] == 1) try work.append(b.a, t);
            }
        }
        const inside = try b.a.alloc(bool, count);
        @memset(inside, false);
        for (reached.items) |i| {
            const to = switch (b.ends[i]) {
                .goto => |to| to,
                .check => |x| x.target,
                .pick, .other => continue,
            };
            const t = @backingInt(to);
            // A jump back uses fuel, and so ends a trace.
            if (t >= count or t <= i or ways[t] != 1 or b.range(i) == null or b.range(t) == null) continue;
            b.after[i] = t;
            inside[t] = true;
        }
        for (reached.items) |i| {
            if (!inside[i] and b.range(i) != null) {
                b.traces[i] = .{ .steps = .{}, .end = .other, .tail = @fromBackingInt(i) };
            }
        }
    }

    fn all(b: *Builder) A.Error!void {
        b.out.clearRetainingCapacity();
        // Pointers into it stay good.
        try b.out.ensureTotalCapacity(b.a, b.raw.len + b.ends.len);
        for (b.registers) |*r| {
            const home, const first = .{ r.home, r.first };
            r.* = .{ .home = home, .first = first };
        }
        for (b.traces, 0..) |*t, i| {
            if (t.*) |*trace| {
                b.now = @intCast(i);
                try b.one(trace);
            }
        }
    }

    fn one(b: *Builder, trace: *Trace) A.Error!void {
        b.reads.clearRetainingCapacity();
        b.copies.clearRetainingCapacity();
        const start = b.out.items.len;
        var i = b.now;
        while (true) {
            const r = b.range(i).?;
            for (b.raw[r.start..][0..r.len]) |s| try b.step(s);
            const then = b.after[i];
            if (then == none) break;
            if (b.ends[i] == .check) {
                try b.step(.{ .check = .{ .of = b.ends[i].check.of, .expected = b.ends[i].check.expected } });
            }
            i = then;
        }
        trace.tail = @fromBackingInt(i);
        trace.end = b.ends[i];
        b.ending = true;
        defer b.ending = false;
        switch (trace.end) {
            .goto => {},
            .pick => |*x| try b.read(.{ .held = &x.of }),
            .check => |*x| try b.read(.{ .held = &x.of }),
            .other => b.terminator(b.body.blocks[i].terminator),
        }
        for (b.copies.items) |r| b.settle(r);
        // A step taken away leaves its place to the ones after it.
        var n = start;
        for (b.out.items[start..]) |s| {
            if (s != .nothing) {
                b.out.items[n] = s;
                n += 1;
            }
        }
        b.out.items.len = n;
        trace.steps = .{ .start = @intCast(start), .len = @intCast(n - start) };
    }

    fn step(b: *Builder, s: Step) A.Error!void {
        const i: u32 = @intCast(b.out.items.len);
        switch (s) {
            .nothing => return,
            .dead => |r| if (b.unsaid(r)) return,
            else => {},
        }
        b.out.appendAssumeCapacity(s);
        switch (b.out.items[i]) {
            .nothing => unreachable,
            .dead => {},
            .live => |r| {
                const x = b.at(r, .live);
                b.settle(r);
                x.version += 1;
                x.gone = false;
                x.taken = false;
                x.last = .{ .live = i };
            },
            .check => |*x| try b.read(.{ .held = &x.of }),
            .quick => |*q| {
                inline for (.{ &q.a, &q.b }) |x| if (x.* == .held) try b.read(.{ .source = x });
                const x = b.write(q.to);
                if (!b.surveying and x.last == .live) {
                    q.fresh = true;
                    b.out.items[x.last.live] = .nothing;
                }
                x.last = .unseen;
                if (!b.surveying and !b.plain and q.does == .use and x.home == b.now and x.first != .read) {
                    try b.copied(i, x, q);
                }
            },
            .compute => |*c| {
                inline for (.{ &c.a, &c.b }) |x| switch (x.*) {
                    .held => try b.read(.{ .arg = x }),
                    .operand => |op| b.operand(op),
                    .number => {},
                };
                switch (c.to) {
                    .register => |r| b.write(r).last = .unseen,
                    .place => |p| b.place(p),
                }
            },
            .other => |k| b.statement(b.body.statements[k]),
            .put => |x| b.statement(b.body.statements[x.statement]),
        }
    }

    /// The register, for something that happens to it here.
    fn at(b: *Builder, r: u32, first: @FieldType(Register, "first")) *Register {
        const x = &b.registers[r];
        if (b.surveying) {
            if (x.home == none) {
                x.home = b.now;
                x.first = first;
            } else if (x.home != b.now) x.home = many;
        } else if (x.trace != b.now) {
            std.debug.assert(x.copy == null);
            x.trace = b.now;
            x.last = .unseen;
            x.gone = false;
            x.taken = false;
            x.version += 1;
        }
        return x;
    }

    /// Whether the end of the life of `r` needs no step.
    fn unsaid(b: *Builder, r: u32) bool {
        // The end of a life counts for no trace: one that starts with a new life cannot see it.
        if (b.surveying) return true;
        const x = &b.registers[r];
        if (!b.plain and x.home != many and x.home != b.now and x.first == .live) return true;
        _ = b.at(r, .read);
        if (x.copy) |i| {
            b.settle(r);
            if (b.out.items[i] == .nothing) {
                x.gone = true;
                return true;
            }
        }
        defer x.last = .unseen;
        if (x.last == .read) {
            if (!b.alone(x)) x.version += 1;
            x.last.read.after = .dead;
            return true;
        }
        x.version += 1;
        return false;
    }

    /// Whether the read that now ends the life of `x` is the only copy of its bits. That copy hands the end of the life
    /// on to its own last read. Any other copy would find the register dead.
    fn alone(b: *const Builder, x: *const Register) bool {
        if (x.lent_version != x.version or x.shared_version == x.version) return false;
        const by = &b.out.items[x.lent];
        return by.* == .quick and by.quick.a == .held and &by.quick.a.held == x.last.read;
    }

    fn write(b: *Builder, r: u32) *Register {
        const x = b.at(r, .write);
        if (x.copy) |i| {
            const fresh = b.out.items[i].quick.fresh;
            b.settle(r);
            // The life that the copy started goes on.
            if (fresh and b.out.items[i] == .nothing) {
                b.out.items[i] = .{ .live = r };
                x.last = .{ .live = i };
            } else x.last = .unseen;
        } else if (x.last == .read) x.last = .unseen;
        if (x.gone) b.unordered = true;
        x.version += 1;
        x.taken = false;
        return x;
    }

    fn read(b: *Builder, site: Site) A.Error!void {
        const held = site.get();
        if (held.part == .nothing) return;
        const x = b.at(held.register, .read);
        if (b.surveying) return;
        if (x.gone) b.unordered = true;
        x.last = .{ .read = held };
        if (x.copy != null) {
            // The move may have gone with a copy of the copy.
            if (x.moved) b.unordered = true;
            const same = switch (x.from) {
                .held => |from| b.registers[from.register].version == x.from_version and
                    b.registers[from.register].trace == b.now,
                .bits => site != .held,
            };
            if (x.needed or x.moved or !same or held.part != .bits) {
                x.needed = true;
            } else {
                try b.reads.append(b.a, .{
                    .site = site,
                    .step = if (site == .held and b.ending) none else @intCast(b.out.items.len - 1),
                    .next = x.reads,
                });
                x.reads = @intCast(b.reads.items.len - 1);
                // It may turn into a read of `from`, whose life cannot end before it.
                if (x.from == .held) b.registers[x.from.held.register].last = .unseen;
                x.moved = held.after != .kept;
            }
        }
        // A copy may have put off taking the bits, so that this read would still find them.
        if (held.after != .kept or x.taken) x.version += 1;
        x.taken = x.taken or held.after != .kept;
    }

    /// Something reads or writes the register that has no `Site`.
    fn mention(b: *Builder, r: u32) void {
        const x = b.at(r, .read);
        if (b.surveying) return;
        if (x.gone or (x.copy != null and x.moved)) b.unordered = true;
        x.needed = true;
        x.last = .unseen;
        x.version += 1;
    }

    /// `x` now holds what the source of `q` does.
    fn copied(b: *Builder, i: u32, x: *Register, q: *const numbers.Quick) A.Error!void {
        x.copy = i;
        x.from = q.a;
        x.own = true;
        x.needed = false;
        x.moved = false;
        x.reads = none;
        try b.copies.append(b.a, q.to);
        if (q.a != .held) return;
        if (q.a.held.part != .bits) {
            x.needed = true;
            return;
        }
        const s = &b.registers[q.a.held.register];
        if (s.copy) |k| {
            const root = b.out.items[k].quick.a;
            if (!s.needed and s.own and (root == .bits or root.held.after == .kept)) {
                x.from = s.from;
                x.from_version = s.from_version;
                x.own = false;
                s.last = .unseen;
                if (x.from == .held) b.registers[x.from.held.register].last = .unseen;
                return;
            }
            s.needed = true;
        }
        x.from_version = s.version;
        if (s.lent_version == s.version) s.shared_version = s.version;
        s.lent_version = s.version;
        s.lent = i;
    }

    /// Nothing reads the copy in `r` from here on. If all that did can read its source, the copy goes.
    fn settle(b: *Builder, r: u32) void {
        if (b.surveying) return;
        const x = &b.registers[r];
        const i = x.copy orelse return;
        x.copy = null;
        if (x.needed or x.reads == none) return;
        const from = b.out.items[i].quick.a;
        var after: @FieldType(Held, "after") = if (x.own and from == .held) from.held.after else .kept;
        var k = x.reads;
        while (k != none) : (k = b.reads.items[k].next) {
            // A copy of the copy, gone too. What read it reads `from`.
            const by = b.reads.items[k].step;
            if (by != none and (b.out.items[by] == .nothing or b.out.items[by] == .live)) continue;
            switch (x.from) {
                .held => |h| {
                    b.reads.items[k].site.get().* = .{ .register = h.register, .part = .bits, .after = after };
                    after = .kept;
                },
                .bits => |bits| switch (b.reads.items[k].site) {
                    .source => |s| s.* = .{ .bits = bits },
                    .arg => |s| s.* = .{ .number = bits },
                    .held => unreachable,
                },
            }
        }
        b.out.items[i] = .nothing;
    }

    fn place(b: *Builder, p: graph.Place) void {
        const h = b.n.home(p.local);
        if (h == .register) b.mention(h.register);
        if (p.path.start > b.body.projections.len or p.path.len > b.body.projections.len - p.path.start) return;
        for (b.body.projections[p.path.start..][0..p.path.len]) |x| {
            if (x == .index) {
                const by = b.n.home(x.index);
                if (by == .register) b.mention(by.register);
            }
        }
    }

    fn operand(b: *Builder, op: graph.Operand) void {
        switch (op) {
            .copy, .move => |p| b.place(p),
            .constant => {},
        }
    }

    fn operands(b: *Builder, r: graph.Range) void {
        if (r.start > b.body.operands.len or r.len > b.body.operands.len - r.start) return;
        for (b.body.operands[r.start..][0..r.len]) |op| b.operand(op);
    }

    fn statement(b: *Builder, s: graph.Statement) void {
        switch (s) {
            .assign => |x| {
                switch (x.value) {
                    .use => |op| b.operand(op),
                    .repeat => |v| b.operand(v.value),
                    .cast => |v| b.operand(v.value),
                    .unary => |v| b.operand(v.value),
                    inline .binary, .checked, .unchecked => |v| {
                        b.operand(v.lhs);
                        b.operand(v.rhs);
                    },
                    .ref => |v| b.place(v.place),
                    .raw_ref => |v| b.place(v.place),
                    .discriminant => |p| b.place(p),
                    .aggregate => |v| b.operands(v.fields),
                    .thread_local, .size_of, .align_of, .runtime_check => {},
                }
                b.place(x.place);
            },
            .set_discriminant => |x| b.place(x.place),
            .assume => |op| b.operand(op),
            .copy_nonoverlapping => |x| {
                b.operand(x.from);
                b.operand(x.to);
                b.operand(x.count);
            },
            .fake_read => |x| b.place(x.place),
            .ascribe => |x| b.place(x.place),
            .mention => |p| b.place(p),
            .storage_live, .storage_dead => |l| b.place(.of(l)),
        }
    }

    fn terminator(b: *Builder, t: graph.Terminator) void {
        switch (t) {
            .switch_int => |x| b.operand(x.value),
            .drop => |x| b.place(x.place),
            .call => |x| {
                b.operand(x.callee);
                b.operands(x.args);
                b.place(x.dest);
            },
            .tail_call => |x| {
                b.operand(x.callee);
                b.operands(x.args);
            },
            .assert => |x| b.operand(x.cond),
            .yield => |x| {
                b.operand(x.value);
                b.place(x.resume_arg);
            },
            .goto,
            .return_,
            .unwind_resume,
            .unwind_terminate,
            .unreachable_,
            .canceled,
            .false_edge,
            .false_unwind,
            => {},
        }
    }
};

test "rust.code.eval joined blocks compute what each step in memory does" {
    const ty = @import("../types/ty.zig");
    const eval = @import("eval.zig");
    const t = std.testing;
    const g = try t.allocator.create(ty.Global);
    defer t.allocator.destroy(g);
    try g.init(t.allocator);
    defer g.deinit();
    const ts: ty.Types = .{ .global = g };
    const two = try ts.make(.{ .tuple = .{ .elems = try ts.list(&.{ .of(.ty, .i32), .of(.ty, .bool) }) } });
    const origin: @import("../body/hir.zig").Origin = .{
        .place = .{ .buffer = @fromBackingInt(0), .node = .none },
        .token = @fromBackingInt(0),
    };
    // The result, two arguments, five numbers, two pairs, two truth values, and a pointer to each of them.
    const types = [_]ty.Ty{ .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, two, two, .bool, .bool };
    var locals: [2 * types.len]graph.LocalInfo = undefined;
    for (types, 0..) |x, i| {
        locals[i] = .{ .ty = x, .mutable = true, .origin = origin };
        locals[types.len + i] = .{
            .ty = try ts.make(.{ .ptr = .{ .ty = x, .mutability = .mut } }),
            .mutable = true,
            .origin = origin,
        };
    }
    const Make = struct {
        a: A,
        ts: ty.Types,
        random: std.Random,
        statements: ArrayList(graph.Statement) = .empty,
        blocks: ArrayList(graph.BlockInfo) = .empty,
        targets: ArrayList(graph.Target) = .empty,
        start: u32 = 0,

        const M = @This();

        fn local(i: u32) graph.Place {
            return .of(@fromBackingInt(i));
        }

        fn number(m: *M) u32 {
            return m.random.intRangeAtMost(u32, 0, 7);
        }

        fn own(m: *M) u32 {
            return m.random.intRangeAtMost(u32, 3, 7);
        }

        fn operand(m: *M) !graph.Operand {
            return switch (m.random.uintLessThan(u8, 8)) {
                0, 1 => .{ .constant = .{
                    .ty = .i32,
                    .value = .{ .term = try m.ts.make(.{ .ct_int = .{
                        .ty = .i32,
                        .w0 = m.random.int(u32) >> m.random.int(u5),
                        .w1 = 0,
                        .w2 = 0,
                        .w3 = 0,
                    } }) },
                } },
                2 => .{ .move = local(m.number()) },
                else => .{ .copy = local(m.number()) },
            };
        }

        fn set(m: *M, to: graph.Place, value: graph.Rvalue) !void {
            try m.statements.append(m.a, .{ .assign = .{ .place = to, .value = value } });
        }

        fn life(m: *M, i: u32, starts: bool) !void {
            const l: graph.Local = @fromBackingInt(i);
            try m.statements.append(m.a, if (starts) .{ .storage_live = l } else .{ .storage_dead = l });
        }

        fn end(m: *M, terminator: graph.Terminator) !void {
            const n: u32 = @intCast(m.statements.items.len);
            try m.blocks.append(m.a, .{
                .origin = origin,
                .statements = .{ .start = m.start, .len = n - m.start },
                .terminator = terminator,
            });
            m.start = n;
        }

        fn here(m: *M) u32 {
            return @intCast(m.blocks.items.len);
        }

        fn any(m: *M, count: u32) graph.Block {
            // The most of all jumps go forward, for programs that end.
            const from = if (m.random.uintLessThan(u8, 4) == 0) 1 else @min(m.here() + 1, count - 1);
            return @fromBackingInt(m.random.intRangeLessThan(u32, from, count));
        }

        fn some(m: *M) !void {
            switch (m.random.uintLessThan(u8, 10)) {
                0, 1, 2 => {
                    const to = m.own();
                    if (m.random.boolean()) {
                        try m.life(to, false);
                        try m.life(to, true);
                    }
                    try m.set(local(to), .{ .use = try m.operand() });
                },
                3, 4 => try m.set(local(m.number()), .{ .binary = .{
                    .op = ([_]graph.BinaryOp{ .add, .sub, .mul, .bit_xor, .shr })[m.random.uintLessThan(usize, 5)],
                    .lhs = try m.operand(),
                    .rhs = try m.operand(),
                } }),
                5 => try m.set(local(10 + m.random.uintLessThan(u32, 2)), .{ .binary = .{
                    .op = .lt,
                    .lhs = try m.operand(),
                    .rhs = try m.operand(),
                } }),
                6 => try m.set(local(m.number()), .{ .unary = .{ .op = .not, .value = try m.operand() } }),
                7 => {
                    // As a temporary of the source: born, written, read and dead.
                    const to = m.own();
                    try m.life(to, false);
                    try m.life(to, true);
                    try m.set(local(to), .{ .use = try m.operand() });
                    try m.set(local(0), .{ .binary = .{
                        .op = .add,
                        .lhs = .{ .copy = local(0) },
                        .rhs = .{ .move = local(to) },
                    } });
                    try m.life(to, false);
                    try m.life(to, true);
                    try m.set(local(to), .{ .use = .{ .copy = local(0) } });
                },
                8 => {
                    const p = 8 + m.random.uintLessThan(u32, 2);
                    try m.life(p, true);
                    try m.set(local(p), .{ .checked = .{
                        .op = .add,
                        .lhs = try m.operand(),
                        .rhs = try m.operand(),
                    } });
                    const field = struct {
                        fn of(pair: u32, i: u32) graph.Place {
                            return .{ .local = @fromBackingInt(pair), .path = .{ .start = i, .len = 1 } };
                        }
                    }.of;
                    if (m.random.boolean()) {
                        try m.end(.{ .assert = .{
                            .cond = .{ .move = field(p, 1) },
                            .expected = false,
                            .message = .{ .overflow = .add },
                            .target = @fromBackingInt(m.here() + 1),
                            .unwind = .unreachable_,
                        } });
                    }
                    // Both parts, as `overflowing_mul` reads them, or one.
                    const first = m.random.boolean();
                    const bits = field(p, 0);
                    const flag = field(p, 1);
                    if (!first and m.random.boolean()) {
                        try m.set(local(10 + m.random.uintLessThan(u32, 2)), .{ .use = .{ .copy = flag } });
                    }
                    try m.set(local(m.own()), .{
                        .use = if (m.random.boolean()) .{ .copy = bits } else .{ .move = bits },
                    });
                    if (m.random.boolean()) try m.set(local(m.own()), .{ .use = .{ .copy = bits } });
                    if (first and m.random.boolean()) {
                        try m.set(local(10 + m.random.uintLessThan(u32, 2)), .{ .use = .{ .copy = flag } });
                    }
                    try m.life(p, false);
                },
                9 => {
                    // Copies that outlive what they copy, and are read in another order than they were made.
                    const p = 8 + m.random.uintLessThan(u32, 2);
                    try m.life(p, true);
                    try m.set(local(p), .{ .checked = .{
                        .op = .add,
                        .lhs = try m.operand(),
                        .rhs = try m.operand(),
                    } });
                    const path: @FieldType(graph.Place, "path") = .{ .start = 0, .len = 1 };
                    for ([_]u32{ 3, 4 }) |to| {
                        try m.life(to, true);
                        try m.set(local(to), .{ .use = .{ .copy = .{ .local = @fromBackingInt(p), .path = path } } });
                    }
                    try m.set(local(10), .{ .use = .{ .copy = .{
                        .local = @fromBackingInt(p),
                        .path = .{ .start = 1, .len = 1 },
                    } } });
                    try m.life(p, false);
                    const last = m.random.intRangeAtMost(u32, 3, 4);
                    try m.set(local(0), .{ .binary = .{
                        .op = .add,
                        .lhs = .{ .copy = local(0) },
                        .rhs = .{ .copy = local(last) },
                    } });
                    try m.set(local(5), .{ .use = .{ .copy = local(7 - last) } });
                },
                else => unreachable,
            }
        }
    };
    var values: u32 = 0;
    var joined: u32 = 0;
    for (0..1_500) |seed| {
        var arena: std.heap.ArenaAllocator = .init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var prng: std.Random.DefaultPrng = .init(seed);
        var m: Make = .{ .a = a, .ts = ts, .random = prng.random() };
        const count = 24;
        for (0..12) |i| {
            if (i == 0 or i > 2) {
                if (i != 0) try m.life(@intCast(i), true);
                if (i < 8) {
                    try m.set(Make.local(@intCast(i)), .{ .use = .{
                        .copy = Make.local(1 + @as(u32, @intCast(i % 2))),
                    } });
                }
            }
        }
        for (10..12) |i| {
            try m.set(Make.local(@intCast(i)), .{ .binary = .{
                .op = .lt,
                .lhs = .{ .copy = Make.local(1) },
                .rhs = .{ .copy = Make.local(2) },
            } });
        }
        while (m.here() < count - 2) {
            for (0..m.random.uintLessThan(u8, 6)) |_| try m.some();
            if (m.here() >= count - 2) break;
            switch (m.random.uintLessThan(u8, 4)) {
                0 => try m.end(.{ .goto = m.any(count) }),
                1, 2 => try m.end(.{ .goto = @fromBackingInt(m.here() + 1) }),
                3 => {
                    const at: u32 = @intCast(m.targets.items.len);
                    try m.targets.append(a, .{ .value = 0, .block = m.any(count) });
                    try m.end(.{ .switch_int = .{
                        .value = .{ .copy = Make.local(10 + m.random.uintLessThan(u32, 2)) },
                        .ty = .bool,
                        .targets = .{ .start = at, .len = 1 },
                        .otherwise = m.any(count),
                    } });
                },
                else => unreachable,
            }
        }
        while (m.here() < count) {
            try m.set(Make.local(0), .{ .binary = .{
                .op = .bit_xor,
                .lhs = .{ .copy = Make.local(0) },
                .rhs = .{ .copy = Make.local(m.own()) },
            } });
            try m.end(.return_);
        }
        const n = m.statements.items.len;
        // Nobody runs it, and it keeps every local in memory.
        for (0..types.len) |i| {
            try m.set(Make.local(@intCast(types.len + i)), .{ .raw_ref = .{
                .mutability = .mut,
                .place = Make.local(@intCast(i)),
            } });
        }
        try m.end(.return_);
        var body: graph.Body = .{
            .phase = .lowered,
            .owner = .none,
            .args = 2,
            .locals = &locals,
            .blocks = m.blocks.items,
            .statements = m.statements.items,
            .statement_origins = &.{},
            .projections = &.{ .{ .field = .{ .index = 0, .ty = .i32 } }, .{ .field = .{ .index = 1, .ty = .bool } } },
            .targets = m.targets.items,
            .operands = &.{},
            .promoted = &.{},
            .asms = &.{},
            .annotations = &.{},
        };
        const args = [_]u128{ m.random.int(u32), m.random.int(u8) };
        const want = eval.evalWithFuel(a, ts, &body, &args, 300);
        body.statements = m.statements.items[0..n];
        body.blocks = m.blocks.items[0..count];
        const got = eval.evalWithFuel(a, ts, &body, &args, 300);
        const known: Numbers = try .create(a, ts, null, &body, .outermost);
        for (known.traces, 0..) |trace, i| {
            if (trace) |x| {
                joined += @intFromBool(@backingInt(x.tail) != i);
            }
        }
        // Which of two faults comes first may differ, and so may how often a jump that only jumps on uses fuel.
        errdefer std.debug.print("seed {d}: want {!}, got {!}\n", .{ seed, want, got });
        if (want) |bits| {
            values += 1;
            try t.expectEqual(bits, try got);
        } else |err| if (err != error.EvalLimit) try t.expect(if (got) |_| false else |_| true);
    }
    try t.expect(values > 180 and joined > 2_000);
}
