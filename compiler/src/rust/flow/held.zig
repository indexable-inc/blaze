//! What a coroutine can hold while it is suspended: what it captured, and each local that has a value at a suspension
//! and is used after it, or may be reached through a borrow. Only auto traits ask. Each capture comes first, in its
//! order, then the types of the locals. The graph is the one that the checks start from, so drops of moved values are
//! still in it, and a local that was moved out whole holds nothing.
const std = @import("std");
const g = @import("graph.zig");
const ty = @import("../types/ty.zig");
const query = @import("../types/query.zig");
const Def = @import("../ids.zig").Def;
const Worker = @import("../items/mod.zig").CrateDatabase.Worker;
const Held = query.Held;
const A = std.mem.Allocator;
const Set = std.DynamicBitSetUnmanaged;
const Order = @import("order.zig").Order;
const Work = @import("order.zig").Work;
const Next = @import("order.zig").Next;

/// For each coroutine in the body of `owner`.
pub fn compute(q: *Worker, owner: Def) query.Error![]const Held {
    return examine(q, owner) catch |err| switch (err) {
        error.OutOfMemory, error.Cycle, error.Reported => |e| e,
        else => q.failed(owner, err),
    };
}

fn examine(q: *Worker, owner: Def) anyerror![]const Held {
    const stored = @import("../body/stored.zig");
    const kept = try stored.sound(q, owner);
    if (!kept.closures) return &.{};
    var arena = std.heap.ArenaAllocator.init(q.query_scratch orelse q.a);
    defer arena.deinit();
    const a = arena.allocator();
    const b = try kept.take(a, q.db, .suspended);
    const local = try a.create(ty.Types.Local);
    try local.init(a);
    const ts: ty.Types = .{ .global = q.db.types.global, .local = local };
    const saved = q.current;
    defer q.current = saved;
    q.current = owner.owner();
    var out: std.ArrayList(Held) = .empty;
    for (try @import("mod.zig").suspended(a, ts, q, &b.h, &b.t)) |c| {
        const list: anyerror!ty.List = if (c.body) |body| types(a, ts, &body, c.record.captures) else |err| err;
        try out.append(q.a, .{
            .def = c.record.def,
            .types = if (list) |known|
                .{ .known = known }
            else |err| if (err == error.OutOfMemory)
                return error.OutOfMemory
            else
                .{ .refused = .{ .state = .of(err), .reason = try q.symbol(@errorName(err)) } },
        });
    }
    std.mem.sortUnstable(Held, out.items, {}, Held.before);
    return out.items;
}

const Row = struct { live: Set, stored: Set, borrowed: Set };

fn types(a: A, ts: ty.Types, b: *const g.Body, captures: anytype) !ty.List {
    // Whether a local is only a name for something else, which no thread boundary sees: the
    // address of a static, or a borrow that exists for the check of a match.
    var named: Set = try .initEmpty(a, b.locals.len);
    for (b.statements) |st| {
        if (st == .assign and st.assign.place.path.len == 0) switch (st.assign.value) {
            .use => |op| if (op == .constant and op.constant.value == .static)
                named.set(@backingInt(st.assign.place.local)),
            .ref => |r| if (r.kind == .fake) named.set(@backingInt(st.assign.place.local)),
            else => {},
        };
    }
    var set: std.array_hash_map.Auto(ty.Ty, void) = .empty;
    const kept = try across(a, b);
    for (b.locals[b.args + 1 ..], b.args + 1..) |info, l| {
        if (kept.isSet(l) and (info.name != .empty or !named.isSet(l))) try set.put(a, info.ty, {});
    }
    const args = try a.alloc(ty.Arg, captures.len + set.count());
    for (args[0..captures.len], captures) |*arg, cap| arg.* = .of(.ty, cap.ty);
    for (args[captures.len..], set.keys()) |*arg, t| arg.* = .of(.ty, t);
    return ts.list(args);
}

/// The locals whose value some suspension has to keep.
pub fn across(a: A, b: *const g.Body) !Set {
    const n = b.locals.len;
    const rows = try a.alloc(Row, b.blocks.len);
    for (rows) |*row| {
        row.* = .{ .live = try .initEmpty(a, n), .stored = try .initEmpty(a, n), .borrowed = try .initEmpty(a, n) };
    }
    var s: Scan = .{
        .b = b,
        .rows = rows,
        .row = .{ .live = try .initEmpty(a, n), .stored = try .initEmpty(a, n), .borrowed = try .initEmpty(a, n) },
    };
    try s.solve(a);
    var out: Set = try .initEmpty(a, n);
    for (b.blocks, 0..) |block, i| {
        const y = switch (block.terminator) {
            .yield => |y| y,
            else => continue,
        };
        s.enter(i);
        s.forward(i);
        // What the yielded value was moved from is gone.
        s.operand(y.value);
        const after = &s.row.live;
        after.unsetAll();
        after.setUnion(rows[@backingInt(y.resume_at)].live);
        // The resumption writes it first.
        if (y.resume_arg.path.len == 0) after.unset(@backingInt(y.resume_arg.local));
        if (y.on_drop) |to| after.setUnion(rows[@backingInt(to)].live);
        after.setUnion(s.row.borrowed);
        after.setIntersection(s.row.stored);
        out.setUnion(after.*);
    }
    return out;
}

/// `live` in a row is what a block needs on entry. The others are what it is entered with.
const Scan = struct {
    b: *const g.Body,
    rows: []Row,
    row: Row,

    fn solve(s: *Scan, a: A) !void {
        const order: Order = try .init(a, s.b);
        const n = order.blocks.len;
        const seen = try a.alloc(bool, n);
        @memset(seen, false);
        seen[0] = true;
        var work: Work = try .init(a, n, .forward);
        work.put(0);
        while (work.pop()) |at| {
            const i = @backingInt(order.blocks[at]);
            s.enter(i);
            s.forward(i);
            s.leave(i);
            var next: Next = .of(s.b, order.blocks[at]);
            while (next.next()) |to| {
                const into = &s.rows[@backingInt(to)];
                const j = order.at[@backingInt(to)];
                var changed = grow(&into.stored, s.row.stored);
                changed = grow(&into.borrowed, s.row.borrowed) or changed;
                if (s.written(i, to)) |l| {
                    if (!into.stored.isSet(l)) {
                        into.stored.set(l);
                        changed = true;
                    }
                }
                if (changed or !seen[j]) work.put(j);
                seen[j] = true;
            }
        }
        work = try .init(a, n, .backward);
        for (0..n) |at| work.put(at);
        while (work.pop()) |at| {
            const i = @backingInt(order.blocks[at]);
            s.row.live.unsetAll();
            var next: Next = .of(s.b, order.blocks[at]);
            while (next.next()) |to| s.row.live.setUnion(s.rows[@backingInt(to)].live);
            s.backward(i);
            if (grow(&s.rows[i].live, s.row.live)) for (order.before(at)) |from| work.put(from);
        }
    }

    fn grow(into: *Set, from: Set) bool {
        const words = (into.bit_length + 63) / 64;
        var new: u64 = 0;
        for (into.masks[0..words], from.masks[0..words]) |*x, y| {
            new |= y & ~x.*;
            x.* |= y;
        }
        return new != 0;
    }

    fn enter(s: *Scan, i: usize) void {
        s.row.stored.unsetAll();
        s.row.stored.setUnion(s.rows[i].stored);
        s.row.borrowed.unsetAll();
        s.row.borrowed.setUnion(s.rows[i].borrowed);
    }

    fn forward(s: *Scan, i: usize) void {
        const r = s.b.blocks[i].statements;
        for (s.b.statements[r.start..][0..r.len]) |st| switch (st) {
            .assign => |x| {
                s.value(x.value);
                s.row.stored.set(@backingInt(x.place.local));
            },
            .storage_live, .storage_dead => |l| {
                s.row.stored.unset(@backingInt(l));
                s.row.borrowed.unset(@backingInt(l));
            },
            .set_discriminant => |x| s.row.stored.set(@backingInt(x.place.local)),
            .assume => |op| s.operand(op),
            .copy_nonoverlapping => |x| for ([_]g.Operand{ x.from, x.to, x.count }) |op| s.operand(op),
            .fake_read, .ascribe, .mention => {},
        };
    }

    /// What the end of block `i` does on its way to every other.
    fn leave(s: *Scan, i: usize) void {
        switch (s.b.blocks[i].terminator) {
            .call => |x| {
                s.operand(x.callee);
                for (s.b.operands[x.args.start..][0..x.args.len]) |op| s.operand(op);
            },
            .yield => |x| s.operand(x.value),
            .switch_int => |x| s.operand(x.value),
            .assert => |x| s.operand(x.cond),
            else => {},
        }
    }

    /// The local that the end of block `i` writes on its way to `to` only.
    fn written(s: *const Scan, i: usize, to: g.Block) ?u32 {
        return switch (s.b.blocks[i].terminator) {
            .call => |x| if (x.target == to) @backingInt(x.dest.local) else null,
            .yield => |x| if (x.resume_at == to) @backingInt(x.resume_arg.local) else null,
            else => null,
        };
    }

    /// A value moved out whole leaves nothing, unless a borrow can still reach where it was.
    fn operand(s: *Scan, op: g.Operand) void {
        if (op != .move or op.move.path.len != 0) return;
        const l = @backingInt(op.move.local);
        if (!s.row.borrowed.isSet(l)) s.row.stored.unset(l);
    }

    fn value(s: *Scan, v: g.Rvalue) void {
        switch (v) {
            .use => |op| s.operand(op),
            inline .repeat, .cast, .unary => |x| s.operand(x.value),
            inline .binary, .checked, .unchecked => |x| {
                s.operand(x.lhs);
                s.operand(x.rhs);
            },
            .aggregate => |x| for (s.b.operands[x.fields.start..][0..x.fields.len]) |op| s.operand(op),
            inline .ref, .raw_ref => |x| {
                // Nobody reads through a borrow that exists for the check of a match.
                if (@TypeOf(x) == @FieldType(g.Rvalue, "ref")) if (x.kind == .fake) return;
                for (s.b.projection(x.place)) |step| if (step == .deref) return;
                s.row.borrowed.set(@backingInt(x.place.local));
            },
            .discriminant, .thread_local, .size_of, .align_of, .runtime_check => {},
        }
    }

    fn backward(s: *Scan, i: usize) void {
        const block = s.b.blocks[i];
        switch (block.terminator) {
            .call => |x| {
                s.write(x.dest);
                s.uses(x.callee);
                for (s.b.operands[x.args.start..][0..x.args.len]) |op| s.uses(op);
            },
            .yield => |x| {
                s.write(x.resume_arg);
                s.uses(x.value);
            },
            .return_ => s.row.live.set(0),
            else => |x| s.uses(x),
        }
        const r = block.statements;
        var at = r.len;
        while (at != 0) {
            at -= 1;
            switch (s.b.statements[r.start + at]) {
                .assign => |x| {
                    s.write(x.place);
                    s.uses(x.value);
                },
                .storage_live, .storage_dead => |l| s.row.live.unset(@backingInt(l)),
                .set_discriminant => {},
                else => |x| s.uses(x),
            }
        }
    }

    fn write(s: *Scan, p: g.Place) void {
        if (p.path.len == 0) s.row.live.unset(@backingInt(p.local)) else for (s.b.projection(p)) |step| {
            if (step == .deref) s.row.live.set(@backingInt(p.local));
            if (step == .index) s.row.live.set(@backingInt(step.index));
        }
    }

    /// Every place in a statement or terminator is read.
    fn uses(s: *Scan, v: anytype) void {
        const V = @TypeOf(v);
        if (V == g.Place) {
            s.row.live.set(@backingInt(v.local));
            for (s.b.projection(v)) |step| if (step == .index) s.row.live.set(@backingInt(step.index));
            return;
        }
        if (V == g.Constant or V == g.Teardown) return;
        if (V == g.Aggregate) return;
        switch (@typeInfo(V)) {
            .optional => if (v) |x| s.uses(x),
            .@"struct" => {
                if (V == @FieldType(g.Rvalue, "aggregate")) {
                    for (s.b.operands[v.fields.start..][0..v.fields.len]) |op| s.uses(op);
                }
                inline for (comptime std.meta.fieldNames(V)) |name| s.uses(@field(v, name));
            },
            .@"union" => switch (v) {
                inline else => |x| s.uses(x),
            },
            else => {},
        }
    }
};
