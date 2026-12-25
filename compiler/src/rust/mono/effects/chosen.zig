//! What a call decides in the function that it calls, by a constant that it passes: `x.load(Acquire)` never comes to
//! the panic of a load with the order `Release`. Only a `bool` and an enum without fields can decide, in a parameter
//! that the function branches on or passes on to one that does. A value that the call does not know counts as every
//! value.
const std = @import("std");
const row = @import("../../effect.zig");
const ty = @import("../../types/ty.zig");
const g = @import("../../flow/graph.zig");
const Map = @import("../../map.zig").Map;
const T = ty.Term;
const A = std.mem.Allocator;
const ArrayList = std.ArrayList;
const testing = std.testing;
const Switch = @FieldType(g.Terminator, "switch_int");

/// The variant, or 0 and 1, of each of the first arguments.
pub const Chosen = struct {
    at: [arguments_max]u8 = @splat(open),

    pub const open = 255;
    pub const none: Chosen = .{};

    pub fn isNone(c: Chosen) bool {
        return c.knows() == 0;
    }

    fn only(c: Chosen, asked: u8) Chosen {
        var out = c;
        for (&out.at, 0..) |*x, i| {
            if (asked >> @intCast(i) & 1 == 0) {
                x.* = open;
            }
        }
        return out;
    }

    fn knows(c: Chosen) u8 {
        var out: u8 = 0;
        for (c.at, 0..) |x, i| {
            if (x != open) {
                out |= @as(u8, 1) << @intCast(i);
            }
        }
        return out;
    }

    pub fn with(c: Chosen, p: Pass) Chosen {
        var out = c;
        out.at[p.to] = switch (p.from) {
            .value => |v| v,
            .param => |i| c.at[i],
        };
        return out;
    }
};
const arguments_max = 8;
/// More values than this, or more ways through one function, and nobody looks.
const values_max = 8;
const ways_max = 64;
/// More pairs of a function and what was chosen for it, and the rest count as open.
pub const pairs_max = 1 << 14;

/// Call `call` of a function, by its place among all its calls, gives argument `to` this value.
pub const Pass = struct { call: u32, to: u8, from: Value };
pub const Value = union(enum) { value: u8, param: u8 };
/// What a function does for some values, where that differs from what it does for all.
pub const Way = struct { chosen: Chosen, calls: []const u32, passes: []const Pass, effects: row.Row };
/// What a function passes whatever it is given, and where that changes what it does.
pub const Function = struct { passes: []const Pass = &.{}, ways: []const Way = &.{} };

/// How many values a `t` can have. Null for a type that decides nothing.
fn count(q: anytype, ts: ty.Types, t: T) error{OutOfMemory}!?u8 {
    if (t == T.bool) return 2;
    if (ts.tag(t) != .adt) return null;
    const d = ts.get(t).adt.def;
    if (q.kind(d) != .enum_) return null;
    const variants = (q.adt(d) catch |err| return if (err == error.OutOfMemory) error.OutOfMemory else null).variants;
    if (variants.len == 0 or variants.len > values_max) return null;
    for (variants) |v| if (v.fields.len != 0) return null;
    return @intCast(variants.len);
}

/// What the constants and the arguments of one body decide there.
pub const Body = struct {
    a: A,
    ts: ty.Types,
    body: *const g.Body,
    writes: ?[]const Write = null,

    const Write = union(enum) { never, once: *const g.Rvalue, unknown };

    /// Where the branch at the end of block `n` goes. Null where nothing decides. A parameter that decides is added to `asked`.
    pub fn taken(b: *Body, q: anytype, n: usize, x: Switch, chosen: Chosen, asked: *u8) error{OutOfMemory}!?g.Block {
        const value = switch (try b.decides(q, n, x) orelse return null) {
            .value => |v| v,
            .param => |p| param: {
                asked.* |= @as(u8, 1) << @intCast(p);
                break :param chosen.at[p];
            },
        };
        if (value == Chosen.open) return null;
        for (b.body.targets[x.targets.start..][0..x.targets.len]) |t| if (t.value == value) return t.block;
        return x.otherwise;
    }

    fn decides(b: *Body, q: anytype, n: usize, x: Switch) error{OutOfMemory}!?Value {
        const place = switch (x.value) {
            .constant => return b.known(q, x.value),
            .copy, .move => |p| p,
        };
        // The bits of an enum are the numbers that the program gave its variants.
        if (x.names == .values) {
            return if (place.path.len == 0 and b.body.locals[@backingInt(place.local)].ty != T.bool)
                null
            else
                b.known(q, x.value);
        }
        const range = b.body.blocks[n].statements;
        var i = range.len;
        while (i > 0) {
            i -= 1;
            const s = &b.body.statements[range.start + i];
            if (s.* != .assign or s.assign.place.local != place.local) continue;
            if (s.assign.place.path.len != 0 or s.assign.value != .discriminant) return null;
            return b.known(q, .{ .copy = s.assign.value.discriminant });
        }
        return null;
    }

    /// Adds what a call passes. `call` is its place among the calls.
    pub fn passes(b: *Body, q: anytype, args: g.Range, call: u32, out: *ArrayList(Pass)) error{OutOfMemory}!void {
        for (b.body.operands[args.start..][0..@min(args.len, arguments_max)], 0..) |op, i| {
            try out.append(b.a, .{ .call = call, .to = @intCast(i), .from = try b.known(q, op) orelse continue });
        }
    }

    /// What `x` always is: a constant, or an argument that nothing writes to and nothing points at.
    fn known(b: *Body, q: anytype, x: g.Operand) error{OutOfMemory}!?Value {
        const t = g.operandType(b.ts, b.body.locals, b.body.projections, x) catch return null;
        const values = try count(q, b.ts, t) orelse return null;
        const found = try b.trace(x) orelse return null;
        return if (found == .value and found.value >= values) null else found;
    }

    fn trace(b: *Body, x: g.Operand) error{OutOfMemory}!?Value {
        var op = x;
        // Each step goes to the only write of a local. The bound ends a circle, which no value starts.
        for (0..8) |_| {
            const place = switch (op) {
                .constant => |k| {
                    if (k.ty != T.bool or k.value != .term or b.ts.tag(k.value.term) != .ct_int) return null;
                    return .{ .value = @intFromBool(b.ts.get(k.value.term).ct_int.w0 != 0) };
                },
                .copy, .move => |p| p,
            };
            const path = b.body.projections[place.path.start..][0..place.path.len];
            const n = @backingInt(place.local);
            const write = (try b.written())[n];
            if (n != 0 and n <= b.body.args)
                return if (path.len == 0 and n <= arguments_max and write == .never)
                    .{ .param = @intCast(n - 1) }
                else
                    null;
            if (write != .once) return null;
            switch (write.once.*) {
                .use => |y| {
                    if (path.len != 0) return null;
                    op = y;
                },
                .aggregate => |y| {
                    if (path.len == 0) {
                        return if (y.kind == .adt and y.fields.len == 0 and y.kind.adt.variant < Chosen.open)
                            .{ .value = @intCast(y.kind.adt.variant) }
                        else
                            null;
                    }
                    // `match (success, failure)`.
                    if (path.len != 1 or y.kind != .tuple or path[0] != .field) return null;
                    op = b.body.operands[y.fields.start + path[0].field.index];
                },
                else => return null,
            }
        }
        return null;
    }

    /// The only write to each local, where it gives the whole value and nothing else can write there.
    fn written(b: *Body) error{OutOfMemory}![]const Write {
        if (b.writes) |w| return w;
        const out = try b.a.alloc(Write, b.body.locals.len);
        @memset(out, .never);
        for (b.body.statements) |*s| switch (s.*) {
            .assign => |*x| {
                switch (x.value) {
                    inline .ref, .raw_ref => |r| out[@backingInt(r.place.local)] = .unknown,
                    else => {},
                }
                const to = &out[@backingInt(x.place.local)];
                to.* = if (to.* == .never and x.place.path.len == 0) .{ .once = &x.value } else .unknown;
            },
            .set_discriminant => |x| out[@backingInt(x.place.local)] = .unknown,
            .storage_live, .storage_dead, .assume, .copy_nonoverlapping, .fake_read, .ascribe, .mention => {},
        };
        for (b.body.blocks) |*block| switch (block.terminator) {
            .call => |x| out[@backingInt(x.dest.local)] = .unknown,
            .yield => |x| out[@backingInt(x.resume_arg.local)] = .unknown,
            // Its destructor has the address.
            .drop => |x| out[@backingInt(x.place.local)] = .unknown,
            else => {},
        };
        b.writes = out;
        return out;
    }

    /// Every choice for the parameters in `asked`, each open too. Null where there are too many.
    pub fn ways(b: *const Body, q: anytype, asked: u8) error{OutOfMemory}!?Ways {
        var out: Ways = .{ .left = 1 };
        for (&out.counts, 0..) |*to, i| {
            if (asked >> @intCast(i) & 1 != 0) {
                to.* = try count(q, b.ts, b.body.locals[i + 1].ty) orelse return null;
                out.left *= to.* + 1;
                if (out.left > ways_max) return null;
            }
        }
        // The last leaves all open.
        out.left -= 1;
        return out;
    }
};

pub const Ways = struct {
    /// 0 for a parameter that decides nothing.
    counts: [arguments_max]u8 = @splat(0),
    left: u32,
    at: u32 = 0,

    pub fn next(w: *Ways) ?Chosen {
        if (w.at == w.left) return null;
        var rest = w.at;
        w.at += 1;
        var out: Chosen = .none;
        for (&out.at, w.counts) |*to, values| {
            const x = rest % (@as(u32, values) + 1);
            rest /= @as(u32, values) + 1;
            if (x != values) to.* = @intCast(x);
        }
        return out;
    }
};

/// The calls of a program, with a vertex more for each pair of a function and what a call chose for it.
pub const Graph = struct {
    starts: []const usize,
    edges: []const u32,
    local: []row.Row,
    trusted: []row.Row,
    names: []const []const u8,
    /// Those past the first `n`.
    pairs: []const Pair = &.{},
    numbers: Map(Pair, u32) = .empty,
    /// The parameters of each function that decide something.
    asks: []const u8 = &.{},

    pub fn find(x: *const Graph, f: u32, chosen: Chosen) u32 {
        if (f >= x.asks.len) return f;
        const kept = chosen.only(x.asks[f]);
        return if (kept.isNone()) f else x.numbers.get(.{ .f = f, .chosen = kept }) orelse f;
    }
};
pub const Pair = struct { f: u32, chosen: Chosen };

/// Null where no call chooses anything.
pub fn expand(a: A, base: Graph, functions: []const Function) error{OutOfMemory}!?Graph {
    const n = base.local.len;
    // What the ways of each function look at, then also what it only passes on.
    const looks = try a.alloc(u8, n);
    @memset(looks, 0);
    var any = false;
    for (functions, looks[0..functions.len]) |f, *to| {
        for (f.ways) |w| {
            to.* |= w.chosen.knows();
            any = true;
        }
    }
    if (!any) return null;
    const asks = try a.dupe(u8, looks);
    var again = true;
    while (again) {
        again = false;
        for (functions, asks[0..functions.len], 0..) |f, *to, i| {
            for (f.passes) |p| {
                if (p.from == .param) {
                    const asked = @as(u8, 1) << @intCast(p.from.param);
                    if (to.* & asked == 0 and asks[base.edges[base.starts[i] + p.call]] >> @intCast(p.to) & 1 != 0) {
                        to.* |= asked;
                        again = true;
                    }
                }
            }
        }
    }
    var numbers: Map(Pair, u32) = .empty;
    var pairs: ArrayList(Pair) = .empty;
    var starts: ArrayList(usize) = try .initCapacity(a, n + 1);
    var edges: ArrayList(u32) = try .initCapacity(a, base.edges.len);
    var local: ArrayList(row.Row) = try .initCapacity(a, n);
    var i: usize = 0;
    while (i < n + pairs.items.len) : (i += 1) {
        const at: Pair = if (i < n) .{ .f = @intCast(i), .chosen = .none } else pairs.items[i - n];
        const f: Function = if (at.f < functions.len) functions[at.f] else .{};
        var calls = base.edges[base.starts[at.f]..base.starts[at.f + 1]];
        var effects = base.local[at.f];
        var passes = f.passes;
        const here = at.chosen.only(looks[at.f]);
        if (!here.isNone()) {
            for (f.ways) |w| {
                if (std.meta.eql(w.chosen, here)) {
                    calls = w.calls;
                    passes = w.passes;
                    effects = w.effects;
                    break;
                }
            }
        }
        try starts.append(a, edges.items.len);
        try local.append(a, effects);
        var p: usize = 0;
        for (calls, 0..) |callee, k| {
            var chosen: Chosen = .none;
            while (p < passes.len and passes[p].call == k) : (p += 1) {
                chosen.at[passes[p].to] = at.chosen.with(passes[p]).at[passes[p].to];
            }
            const kept = chosen.only(asks[callee]);
            const to: u32 = if (kept.isNone()) callee else to: {
                const slot = try numbers.getOrPut(a, .{ .f = callee, .chosen = kept });
                if (!slot.found_existing) {
                    if (pairs.items.len == pairs_max) {
                        slot.value_ptr.* = callee;
                    } else {
                        slot.value_ptr.* = @intCast(n + pairs.items.len);
                        try pairs.append(a, slot.key_ptr.*);
                    }
                }
                break :to slot.value_ptr.*;
            };
            try edges.append(a, to);
        }
    }
    try starts.append(a, edges.items.len);
    const trusted = try a.alloc(row.Row, i);
    const names = try a.alloc([]const u8, i);
    @memcpy(trusted[0..n], base.trusted);
    @memcpy(names[0..n], base.names);
    for (pairs.items, trusted[n..], names[n..]) |x, *mask, *name| {
        mask.* = base.trusted[x.f];
        name.* = base.names[x.f];
    }
    return .{
        .starts = starts.items,
        .edges = edges.items,
        .local = local.items,
        .trusted = trusted,
        .names = names,
        .pairs = pairs.items,
        .numbers = numbers,
        .asks = asks,
    };
}

test "rust.effects a choice counts where the callee decides by it, also when another function passes it on" {
    var arena: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    // 0 calls 1 with the value 2. 1 passes it on to 2, which calls 3 unless it has 2. 4 calls 1 with what nobody knows.
    var local = [_]row.Row{ 0, 0, 0, 1, 0 };
    var trusted: [5]row.Row = @splat(0);
    const names: [5][]const u8 = @splat("");
    const base: Graph = .{
        .starts = &.{ 0, 1, 2, 3, 3, 4 },
        .edges = &.{ 1, 2, 3, 1 },
        .local = &local,
        .trusted = &trusted,
        .names = &names,
    };
    var two: Chosen = .none;
    two.at[1] = 2;
    const functions = [_]Function{
        .{ .passes = &.{.{ .call = 0, .to = 0, .from = .{ .value = 2 } }} },
        .{ .passes = &.{.{ .call = 0, .to = 1, .from = .{ .param = 0 } }} },
        .{ .ways = &.{.{ .chosen = two, .calls = &.{}, .passes = &.{}, .effects = 0 }} },
        .{},
        .{},
    };
    const made = (try expand(a, base, &functions)).?;
    const rows = try @import("graph.zig").settle(row.Row, a, made.starts, made.edges, made.local, 0);
    try testing.expectEqualSlices(row.Row, &.{ 0, 1, 1, 1, 1 }, rows[0..5]);
    try testing.expectEqual(2, made.pairs.len);
    try testing.expect(made.find(1, .{ .at = .{ 2, 0, 0, 0, 0, 0, 0, 0 } }) >= 5);
    try testing.expectEqual(null, try expand(a, base, &@as([5]Function, @splat(.{}))));
}

test "rust.effects the ways are every known part of the values but none" {
    var ways: Ways = .{ .counts = .{ 0, 2, 0, 1, 0, 0, 0, 0 }, .left = 5 };
    var seen: usize = 0;
    while (ways.next()) |c| : (seen += 1) try testing.expect(!c.isNone());
    try testing.expectEqual(5, seen);
}
