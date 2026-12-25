//! What the form says of a loop is what its turns do. Random programs run in the interpreter, and each claim is
//! compared with every turn. A claim that is wrong by one must be found.
const std = @import("std");
const ssa = @import("../../ssa/mod.zig");
const loop_form = @import("../loop_form.zig");
const random = ssa.testing.random;
const Form = loop_form.Form;
const Value = ssa.Interp.Value;
const A = std.mem.Allocator;
const Id = ssa.ValueId;
const NONE = ssa.NONE;
const testing = std.testing;

// By hand: what no run can show, that a claim is as strong as it should be

/// `fn(p, q, n, x)` with one loop: `i` from 0 to `n`, and `s` from 0 on.
const Turn = struct {
    b: *ssa.SsaBuilder,
    p: Id,
    q: Id,
    x: Id,
    i: Id,
    s: Id,
    /// A question before the end of the turn goes there when the answer is no.
    out: ssa.BlockId,

    fn word(t: Turn, base: Id, more: u32) !Id {
        return t.b.load64(try t.b.gep(base, t.i, 8), more);
    }

    fn put(t: Turn, base: Id, more: u32, v: Id) !void {
        try t.b.store64(try t.b.gep(base, t.i, 8), v, more);
    }

    /// Goes on only where `cond` holds.
    fn insist(t: Turn, cond: Id) !void {
        const on = try t.b.createBlock();
        try t.b.branch(cond, on, t.out);
        try t.b.sealBlock(on);
        t.b.switchToBlock(on);
    }
};

fn formOf(a: A, turn: *const fn (Turn) anyerror!Id) !Form {
    var b = try ssa.SsaBuilder.init(a, "loop", &.{ .ptr, .ptr, .u64, .u64 }, .u64);
    const entry = try b.createBlock();
    const head = try b.createBlock();
    const out = try b.createBlock();
    const done = try b.createBlock();
    b.switchToBlock(entry);
    const zero = try b.constU64(0);
    const p, const q, const n, const x = .{ try b.param(0), try b.param(1), try b.param(2), try b.param(3) };
    try b.writeVar(0, entry, zero);
    try b.writeVar(1, entry, zero);
    try b.branch(try b.cmp(.cmp_eq, n, zero), done, head);
    b.switchToBlock(head);
    const i = try b.readVar(0, head);
    const s = try turn(.{ .b = &b, .p = p, .q = q, .x = x, .i = i, .s = try b.readVar(1, head), .out = out });
    const next = try b.add(i, try b.constU64(1));
    try b.writeVar(0, b.current_block, next);
    try b.writeVar(1, b.current_block, s);
    try b.branch(try b.cmp(.cmp_ult, next, n), head, done);
    for ([_]ssa.BlockId{ head, out, done }) |block| try b.sealBlock(block);
    b.switchToBlock(out);
    try b.trap();
    b.switchToBlock(done);
    try b.ret(try b.readVar(1, done));
    const f = try a.create(ssa.Function);
    f.* = try b.finish();
    const r = (try loop_form.Reader.init(a, f, &.{})).?;
    const heads = try r.heads();
    try testing.expectEqual(1, heads.len);
    return r.form(heads[0]);
}

const bodies = struct {
    fn checkedSum(t: Turn) !Id {
        const s = try t.b.add(t.s, try t.word(t.p, 0));
        try t.insist(try t.b.cmp(.cmp_ule, t.s, s));
        return s;
    }

    fn least(t: Turn) !Id {
        const v = try t.word(t.p, 0);
        return t.b.select(.u64, try t.b.cmp(.cmp_ult, v, t.s), v, t.s);
    }

    fn sometimes(t: Turn) !Id {
        const v = try t.word(t.p, 0);
        return t.b.select(.u64, try t.b.cmp(.cmp_ult, v, t.x), try t.b.add(t.s, v), t.s);
    }

    fn chain(t: Turn) !Id {
        return t.b.mul(try t.b.add(t.s, try t.word(t.p, 0)), t.x);
    }

    fn last(t: Turn) !Id {
        return t.word(t.p, 0);
    }

    fn other(t: Turn) !Id {
        try t.put(t.p, 0, try t.word(t.q, 0));
        return t.s;
    }

    fn up(t: Turn) !Id {
        try t.put(t.p, 8, try t.word(t.p, 0));
        return t.s;
    }

    fn down(t: Turn) !Id {
        try t.put(t.p, 0, try t.word(t.p, 8));
        return t.s;
    }

    fn found(t: Turn) !Id {
        try t.insist(try t.b.cmp(.cmp_ne, try t.word(t.p, 0), t.x));
        return t.s;
    }

    fn table(t: Turn) !Id {
        const k = try t.word(t.p, 0);
        try t.insist(try t.b.cmp(.cmp_ult, k, t.x));
        return t.b.add(t.s, try t.b.load64(try t.b.gep(t.q, k, 8), 0));
    }

    fn follows(t: Turn) !Id {
        return t.b.load64(t.s, 0);
    }

    fn atomic(t: Turn) !Id {
        return t.b.atomicLoad(.u64, t.p);
    }
};

test "the form names what a turn hands on, where it goes and what it asks" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const eq = testing.expectEqual;
    for ([_]struct { *const fn (Turn) anyerror!Id, loop_form.Carried.Kind }{
        .{ bodies.checkedSum, .add }, .{ bodies.least, .least }, .{ bodies.sometimes, .add },
        .{ bodies.chain, .chain },    .{ bodies.last, .last },   .{ bodies.follows, .chain },
    }) |case| {
        const form = try formOf(a, case[0]);
        errdefer std.debug.print("a loop that carries {t}\n", .{case[1]});
        try eq(null, form.refused);
        try eq(1, form.counters.len);
        try eq(1, form.carried.len);
        try eq(case[1], form.carried[0].kind);
        try eq(case[0] == bodies.checkedSum, form.carried[0].checked);
        try eq(case[0] == bodies.sometimes, form.carried[0].sometimes);
    }
    for ([_]struct { *const fn (Turn) anyerror!Id, loop_form.Pair.How, u32 }{
        .{ bodies.other, .ask, 0 }, .{ bodies.up, .later, 1 }, .{ bodies.down, .apart, 0 },
    }) |case| {
        const form = try formOf(a, case[0]);
        const p = for (form.pairs) |p| {
            if (!form.accesses[p.other].write) break p;
        } else return error.NoPair;
        try eq(case[1], p.how);
        try eq(case[2], p.turns);
        try testing.expect(!p.within);
    }
    const asks = loop_form.Exit.Asks;
    for ([_]struct { *const fn (Turn) anyerror!Id, asks }{
        .{ bodies.checkedSum, .{ .overflow = true } },
        .{ bodies.found, .{ .data = true } },
        .{ bodies.table, .{ .data = true } },
    }) |case| {
        const form = try formOf(a, case[0]);
        try eq(2, form.exits.len);
        try testing.expect(form.exits[0].panics and !form.exits[1].panics);
        try eq(case[1], form.exits[0].asks);
        try testing.expect(form.exits[1].asks.onlyCount());
    }
    const looked = try formOf(a, bodies.table);
    try eq(loop_form.Access.How.scattered, looked.accesses[1].how);
    try testing.expect(looked.accesses[1].below != null and looked.accesses[1].object != NONE);
    try eq(loop_form.Why.effect, (try formOf(a, bodies.atomic)).refused.?.why);
}

const Lie = enum { none, step, turns, apart, always, part };

/// Follows the loops of one module.
const Follow = struct {
    watch: ssa.Interp.Watch = .{ .came = came, .did = did },
    a: A,
    m: *const ssa.Module,
    /// By function, and then by loop.
    loops: []const []Loop,
    wrong: ?[]const u8 = null,
    sums: usize = 0,
    pairs: usize = 0,

    const Touched = struct { access: u32, turn: u64, at: u64 };
    const Loop = struct {
        r: *const loop_form.Reader,
        form: Form,
        /// What each phi of the head was in the first turn.
        first: std.AutoHashMapUnmanaged(Id, u64) = .empty,
        turn: u64 = 0,
        touched: std.ArrayList(Touched) = .empty,
        seen: std.AutoHashMapUnmanaged(ssa.BlockId, void) = .empty,
    };

    fn fault(w: *Follow, what: []const u8) void {
        if (w.wrong == null) w.wrong = what;
    }

    fn loopsOf(w: *Follow, f: *const ssa.Function) []Loop {
        return w.loops[(@intFromPtr(f) - @intFromPtr(w.m.functions.items.ptr)) / @sizeOf(ssa.Function)];
    }

    /// Objects lie far from each other.
    fn number(v: Value) ?u64 {
        return switch (v) {
            .word => |x| x,
            .slot => |s| ((@as(u64, s.base) + 1) << 32) +% s.off,
            else => null,
        };
    }

    fn came(
        watch: *ssa.Interp.Watch,
        f: *const ssa.Function,
        values: []const Value,
        block: ssa.BlockId,
        from: ssa.BlockId,
    ) void {
        const w: *Follow = @alignCast(@fieldParentPtr("watch", watch));
        for (w.loopsOf(f)) |*l| {
            if (block == l.form.head) {
                if (from != NONE and l.form.has(from)) {
                    l.turn += 1;
                    for (l.form.exits) |e| {
                        if (e.always and !l.seen.contains(e.from)) w.fault("a question that each turn asks");
                    }
                    for (l.form.accesses) |x| {
                        if (x.always and !l.seen.contains(x.block)) w.fault("an access in each turn");
                    }
                } else {
                    l.turn = 0;
                    l.touched.clearRetainingCapacity();
                    l.first.clearRetainingCapacity();
                    for (l.form.counters) |c| {
                        if (number(values[c.phi])) |x| l.first.put(w.a, c.phi, x) catch @panic("memory");
                    }
                }
                l.seen.clearRetainingCapacity();
                for (l.form.counters) |c| w.compare(l, values, c.phi);
            }
            if (l.form.has(block)) l.seen.put(w.a, block, {}) catch @panic("memory");
        }
    }

    fn did(watch: *ssa.Interp.Watch, f: *const ssa.Function, values: []const Value, inst: Id) void {
        const w: *Follow = @alignCast(@fieldParentPtr("watch", watch));
        for (w.loopsOf(f)) |*l| {
            if (!l.form.has(l.r.store.home[inst])) continue;
            w.compare(l, values, inst);
            for (l.form.accesses, 0..) |x, k| if (x.inst == inst) w.touch(f, l, values, @intCast(k));
        }
    }

    fn sum(l: *const Loop, values: []const Value, s: loop_form.Sum) ?u64 {
        var all = s.at +% s.turn.at *% l.turn;
        if (s.turn.by) |p| all +%= (number(values[p.value]) orelse return null) *% p.times *% l.turn;
        for (s.list()) |p| {
            const counts = for (l.form.counters) |c| {
                if (c.phi == p.value) break true;
            } else false;
            all +%= p.times *% if (counts)
                l.first.get(p.value) orelse return null
            else
                number(values[p.value]) orelse return null;
        }
        return all;
    }

    fn compare(w: *Follow, l: *const Loop, values: []const Value, id: Id) void {
        const s = l.form.sums.get(id) orelse return;
        const real = number(values[id]) orelse return;
        const said = sum(l, values, s) orelse return;
        w.sums += 1;
        if (real != said) w.fault("a sum");
    }

    fn touch(w: *Follow, f: *const ssa.Function, l: *Loop, values: []const Value, k: u32) void {
        const x = l.form.accesses[k];
        const i = f.insts.get(x.inst);
        const at = (number(values[i.lhs]) orelse return) +% if (x.write) i.aux else i.rhs;
        if (sum(l, values, x.place)) |said| if (said != at) w.fault("an address");
        for (l.form.pairs) |p| {
            if (p.write != k and p.other != k or p.how == .ask or p.how == .unknown) continue;
            const other = if (p.write == k) p.other else p.write;
            const o = l.form.accesses[other];
            for (l.touched.items) |t| {
                if (t.access != other or at -% t.at >= o.width and t.at -% at >= x.width) continue;
                w.pairs += 1;
                const turns = l.turn - t.turn;
                // A read before the write is no matter. In one turn both keep their order, and `within` tells.
                if (o.write == false) continue;
                if (turns == 0) {
                    if (!x.write and !p.within) w.fault("what the turn itself writes");
                } else if (p.how == .apart or turns < p.turns) w.fault("two accesses");
            }
        }
        l.touched.append(w.a, .{ .access = k, .turn = l.turn, .at = at }) catch @panic("memory");
    }
};

fn plant(form: *Form, lie: Lie) void {
    switch (lie) {
        .none => {},
        .step => for (@constCast(form.counters)) |c| {
            form.sums.getPtr(c.phi).?.turn.at +%= 1;
        },
        .turns => for (@constCast(form.pairs)) |*p| {
            if (p.how == .later) p.turns += 1;
        },
        .apart => for (@constCast(form.pairs)) |*p| {
            if (p.how != .apart) p.* = .{ .write = p.write, .other = p.other, .how = .apart };
        },
        .always => for (@constCast(form.accesses)) |*x| {
            x.always = true;
        },
        .part => {
            var it = form.sums.valueIterator();
            while (it.next()) |s| {
                if (s.len != 0) {
                    s.parts[0].times +%= 1;
                }
            }
        },
    }
}

fn follow(comptime optimized: bool, comptime lie: Lie) type {
    return struct {
        var sums: usize = 0;
        var pairs: usize = 0;
        var read: usize = 0;
        var found: usize = 0;

        fn one(gpa: A, m: *ssa.Module, run: *const random.Run) !usize {
            var arena = std.heap.ArenaAllocator.init(std.heap.smp_allocator);
            defer arena.deinit();
            const a = arena.allocator();
            if (optimized) {
                _ = try @import("../../opt.zig").optimizeModule(gpa, m);
                if (run.loud) random.show(m, "after");
            }
            const all = try a.alloc([]Follow.Loop, m.functions.items.len);
            for (m.functions.items, all) |*f, *loops| {
                loops.* = &.{};
                const r = try loop_form.Reader.init(a, f, &.{}) orelse continue;
                var list: std.ArrayList(Follow.Loop) = .empty;
                for (try r.heads()) |h| {
                    var form = try r.form(h);
                    if (form.refused != null) continue;
                    plant(&form, lie);
                    try list.append(a, .{ .r = r, .form = form });
                }
                read += list.items.len;
                loops.* = list.items;
            }
            var w: Follow = .{ .a = a, .m = m, .loops = all };
            random.watch = &w.watch;
            defer random.watch = null;
            var compared: usize = 0;
            for (run.input) |input| {
                var no: ?ssa.Interp.Lie = null;
                compared += @intFromBool(try random.outcome(gpa, m, random.main, input, &no) != null);
                if (w.wrong) |what| {
                    found += 1;
                    if (lie != .none) break;
                    std.debug.print("the form is wrong about {s}, with {any}\n", .{ what, input });
                    return error.Different;
                }
            }
            sums += w.sums;
            pairs += w.pairs;
            return @max(compared, 4);
        }
    };
}

test "random programs do in each turn what the form says" {
    const a = testing.allocator;
    inline for (.{ follow(false, .none), follow(true, .none) }) |T| {
        try random.each(a, 400, T.one);
        try testing.expect(T.read > 40 and T.sums > 10_000 and T.pairs > 100);
    }
}

// Each reader builds a private form. Share the program and its reference
// outcomes, never the facts that plant deliberately spoils.
const Witnesses = struct {
    const lies = [_]Lie{ .step, .turns, .apart, .always, .part };

    fn one(a: A, m: *ssa.Module, run: *const random.Run) !usize {
        var compared: usize = 0;
        inline for (lies) |lie| {
            const T = follow(false, lie);
            if (T.found == 0) compared = @max(compared, try T.one(a, m, run));
        }
        return compared;
    }

    fn complete() bool {
        inline for (lies) |lie| if (follow(false, lie).found == 0) return false;
        return true;
    }
};

test "a form that is wrong by one is found out" {
    inline for (Witnesses.lies) |lie| follow(false, lie).found = 0;
    try random.until(testing.allocator, 400, Witnesses.one, Witnesses.complete);
    inline for (Witnesses.lies) |lie| {
        errdefer std.debug.print("{t} was not found\n", .{lie});
        try testing.expect(follow(false, lie).found != 0);
    }
}
