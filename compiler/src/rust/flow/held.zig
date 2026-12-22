//! What a coroutine can hold while it is suspended: what it captured, and each local that has a
//! value at a suspension and is used after it, or may be reached through a borrow. Only auto
//! traits ask. The graph is the one that the checks start from, so drops of moved values are
//! still in it, and a local that was moved out whole holds nothing.
const std = @import("std");
const g = @import("graph.zig");
const ty = @import("../types/ty.zig");
const query = @import("../types/query.zig");
const Def = @import("../ids.zig").Def;
const Worker = @import("../items/mod.zig").CrateDatabase.Worker;
const Held = @import("../items/signature.zig").Held;
const A = std.mem.Allocator;
const Set = std.DynamicBitSetUnmanaged;

/// For each coroutine in the body of `owner`.
pub fn compute(q: *Worker, owner: Def) query.Error![]const Held {
    return examine(q, owner) catch |err| switch (err) {
        error.OutOfMemory, error.Cycle, error.Reported => |e| e,
        else => q.failed(owner, err),
    };
}

fn examine(q: *Worker, owner: Def) anyerror![]const Held {
    const stored = @import("../body/stored.zig");
    const b = try stored.sound(q, owner);
    var arena = std.heap.ArenaAllocator.init(q.query_scratch orelse q.a);
    defer arena.deinit();
    const a = arena.allocator();
    const local = try a.create(ty.Types.Local);
    try local.init(a);
    const ts: ty.Types = .{ .global = q.db.types.global, .local = local };
    const saved = q.current;
    defer q.current = saved;
    q.current = owner.owner();
    var out: std.ArrayList(Held) = .empty;
    for (try @import("mod.zig").suspended(a, ts, q, &b.h, &b.t, q.db.crates[owner.crate].options.edition)) |c| {
        const list: anyerror!ty.List = if (c.body) |body| types(a, ts, &body, c.record.captures) else |err| err;
        try out.append(q.a, .{ .def = c.record.def, .types = if (list) |known| .{ .known = known } else |err| if (err == error.OutOfMemory) return error.OutOfMemory else .{ .refused = .{ .state = .of(err), .reason = @errorName(err) } } });
    }
    std.mem.sortUnstable(Held, out.items, {}, Held.before);
    return out.items;
}

const Row = struct { live: Set, stored: Set, borrowed: Set };

fn types(a: A, ts: ty.Types, b: *const g.Body, captures: anytype) !ty.List {
    // Whether a local is only a name for something else, which no thread boundary sees: the
    // address of a static, or a borrow that exists for the check of a match.
    var named: Set = try .initEmpty(a, b.locals.len);
    for (b.statements) |st| if (st == .assign and st.assign.place.path.len == 0) switch (st.assign.value) {
        .use => |op| if (op == .constant and op.constant.value == .static) named.set(@backingInt(st.assign.place.local)),
        .ref => |r| if (r.kind == .fake) named.set(@backingInt(st.assign.place.local)),
        else => {},
    };
    var set: std.array_hash_map.Auto(ty.Ty, void) = .empty;
    for (captures) |cap| try set.put(a, cap.ty, {});
    const kept = try across(a, b);
    for (b.locals[b.args + 1 ..], b.args + 1..) |info, l| {
        if (kept.isSet(l) and (info.name != .empty or !named.isSet(l))) try set.put(a, info.ty, {});
    }
    const args = try a.alloc(ty.Arg, set.count());
    for (args, set.keys()) |*arg, t| arg.* = .of(.ty, t);
    return ts.list(args);
}

/// The locals whose value some suspension has to keep.
pub fn across(a: A, b: *const g.Body) !Set {
    const n = b.locals.len;
    const rows = try a.alloc(Row, b.blocks.len);
    for (rows) |*row| row.* = .{ .live = try .initEmpty(a, n), .stored = try .initEmpty(a, n), .borrowed = try .initEmpty(a, n) };
    var s: Scan = .{ .b = b, .rows = rows, .row = .{ .live = try .initEmpty(a, n), .stored = try .initEmpty(a, n), .borrowed = try .initEmpty(a, n) } };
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
        const n = s.rows.len;
        const seen = try a.alloc(bool, n);
        @memset(seen, false);
        seen[0] = true;
        var again = true;
        while (again) {
            again = false;
            for (0..n) |i| {
                if (!seen[i]) continue;
                s.enter(i);
                s.forward(i);
                var next: Next = .{ .b = s.b, .t = s.b.blocks[i].terminator };
                while (next.next()) |to| {
                    s.leave(i, to);
                    const j = @backingInt(to);
                    const into = &s.rows[j];
                    const before = into.stored.count() + into.borrowed.count();
                    into.stored.setUnion(s.row.stored);
                    into.borrowed.setUnion(s.row.borrowed);
                    if (!seen[j] or before != into.stored.count() + into.borrowed.count()) again = true;
                    seen[j] = true;
                    // The edges differ in what the terminator writes.
                    s.enter(i);
                    s.forward(i);
                }
            }
        }
        again = true;
        while (again) {
            again = false;
            var i = n;
            while (i != 0) {
                i -= 1;
                if (!seen[i]) continue;
                s.row.live.unsetAll();
                var next: Next = .{ .b = s.b, .t = s.b.blocks[i].terminator };
                while (next.next()) |to| s.row.live.setUnion(s.rows[@backingInt(to)].live);
                s.backward(i);
                if (s.row.live.eql(s.rows[i].live)) continue;
                again = true;
                s.rows[i].live.unsetAll();
                s.rows[i].live.setUnion(s.row.live);
            }
        }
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

    /// What the end of block `i` does on its way to `to`.
    fn leave(s: *Scan, i: usize, to: g.Block) void {
        switch (s.b.blocks[i].terminator) {
            .call => |x| {
                s.operand(x.callee);
                for (s.b.operands[x.args.start..][0..x.args.len]) |op| s.operand(op);
                if (x.target == to) s.row.stored.set(@backingInt(x.dest.local));
            },
            .yield => |x| {
                s.operand(x.value);
                if (x.resume_at == to) s.row.stored.set(@backingInt(x.resume_arg.local));
            },
            .switch_int => |x| s.operand(x.value),
            .assert => |x| s.operand(x.cond),
            else => {},
        }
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
                if (V == @FieldType(g.Rvalue, "aggregate")) for (s.b.operands[v.fields.start..][0..v.fields.len]) |op| s.uses(op);
                inline for (comptime std.meta.fieldNames(V)) |name| s.uses(@field(v, name));
            },
            .@"union" => switch (v) {
                inline else => |x| s.uses(x),
            },
            else => {},
        }
    }
};

/// The blocks that a terminator leads to.
const Next = struct {
    b: *const g.Body,
    t: g.Terminator,
    at: usize = 0,

    fn next(n: *Next) ?g.Block {
        while (true) {
            const i = n.at;
            n.at += 1;
            const found: ?g.Block = switch (n.t) {
                .goto => |to| if (i == 0) to else return null,
                .switch_int => |x| if (i < x.targets.len) n.b.targets[x.targets.start + i].block else if (i == x.targets.len) x.otherwise else return null,
                inline .drop, .assert => |x| if (i == 0) x.target else if (i == 1) cleanup(x.unwind) else return null,
                .call => |x| if (i == 0) x.target else if (i == 1) cleanup(x.unwind) else return null,
                .yield => |x| if (i == 0) x.resume_at else if (i == 1) x.on_drop else return null,
                .false_edge => |x| if (i == 0) x.real else if (i == 1) x.imaginary else return null,
                .false_unwind => |x| if (i == 0) x.real else if (i == 1) cleanup(x.unwind) else return null,
                .return_, .canceled, .unwind_resume, .unwind_terminate, .unreachable_, .tail_call => return null,
            };
            if (found) |to| return to;
        }
    }
    fn cleanup(u: g.Unwind) ?g.Block {
        return if (u == .cleanup) u.cleanup else null;
    }
};
