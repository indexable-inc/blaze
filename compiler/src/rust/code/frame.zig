//! Reuse an aggregate's address only when all of its uses lie inside
//! one storage interval in one block. No backedge or unwind can enter it.
const std = @import("std");
const g = @import("../flow/graph.zig");
const lower = @import("lower.zig");
const ty = @import("../types/ty.zig");
const A = std.mem.Allocator;

pub const Life = struct {
    state: enum { fresh, live, dead, pinned } = .fresh,
    block: usize = 0,
    root: u32,
};

const Survey = struct {
    lives: []Life,
    block: ?usize = null,

    fn get(s: Survey, l: g.Local) !*Life {
        if (@backingInt(l) >= s.lives.len) return error.InvalidLocal;
        return &s.lives[@backingInt(l)];
    }

    fn see(s: Survey, p: g.Place) !void {
        const life = try s.get(p.local);
        if (life.state != .live or s.block != life.block) life.state = .pinned;
    }

    fn operand(s: Survey, op: g.Operand) !void {
        switch (op) {
            .copy, .move => |p| try s.see(p),
            .constant => {},
        }
    }

    fn statement(s: Survey, st: g.Statement) !void {
        switch (st) {
            .storage_live => |l| {
                const life = try s.get(l);
                life.state = if (life.state == .fresh) .live else .pinned;
                life.block = s.block.?;
            },
            .storage_dead => |l| {
                const life = try s.get(l);
                life.state = if (life.state == .live and life.block == s.block.?) .dead else .pinned;
            },
            .assign => |x| {
                try s.see(x.place);
                switch (x.value) {
                    inline .ref, .raw_ref => |r| (try s.get(r.place.local)).state = .pinned,
                    .use => |o| try s.operand(o),
                    inline .repeat, .cast, .unary => |r| try s.operand(r.value),
                    inline .binary, .checked, .unchecked => |r| {
                        try s.operand(r.lhs);
                        try s.operand(r.rhs);
                    },
                    .discriminant => |p| try s.see(p),
                    .thread_local, .size_of, .align_of, .runtime_check, .aggregate => {},
                }
            },
            .set_discriminant => |x| try s.see(x.place),
            .assume => |o| try s.operand(o),
            .copy_nonoverlapping => |x| {
                try s.operand(x.from);
                try s.operand(x.to);
                try s.operand(x.count);
            },
            .fake_read, .ascribe, .mention => return error.BorrowStatementAfterLowering,
        }
    }

    fn end(s: Survey, term: g.Terminator) !void {
        switch (term) {
            .switch_int => |x| try s.operand(x.value),
            .call => |x| {
                try s.operand(x.callee);
                try s.see(x.dest);
            },
            .tail_call => |x| try s.operand(x.callee),
            .drop => |x| {
                try s.see(x.place);
                if (x.with) |w| if (w == .call) try s.see(w.call.context);
            },
            .assert => |x| {
                try s.operand(x.cond);
                switch (x.message) {
                    .bounds => |m| {
                        try s.operand(m.len);
                        try s.operand(m.index);
                    },
                    .misaligned => |m| {
                        try s.operand(m.required);
                        try s.operand(m.found);
                    },
                    .invalid_enum => |o| try s.operand(o),
                    .overflow, .overflow_neg, .div_by_zero, .rem_by_zero, .null_pointer, .resumed => {},
                }
            },
            .yield => |x| {
                try s.operand(x.value);
                try s.see(x.resume_arg);
            },
            .return_, .unwind_resume, .unwind_terminate, .unreachable_, .canceled, .goto, .false_edge, .false_unwind => {},
        }
    }
};

pub fn plan(a: A, b: *const g.Body) ![]Life {
    if (b.frame != null or b.session.len != 0) return &.{};
    var deaths: usize = 0;
    for (b.statements) |st| if (st == .storage_dead) {
        deaths += 1;
        if (deaths == 2) break;
    };
    if (deaths < 2) return &.{};

    const lives = try a.alloc(Life, b.locals.len);
    errdefer a.free(lives);
    for (lives, 0..) |*life, i| life.* = .{ .root = @intCast(i), .state = if (i <= b.args) .pinned else .fresh };
    var s: Survey = .{ .lives = lives };
    // Pooled operands include call arguments. Their addresses can cross the block boundary.
    for (b.operands) |o| try s.operand(o);
    for (b.blocks, 0..) |block, i| {
        s.block = i;
        for (try lower.range(g.Statement, b.statements, block.statements)) |st| try s.statement(st);
        s.block = null;
        try s.end(block.terminator);
    }

    // Only identical concrete types share storage, including alignment.
    var free: std.AutoHashMapUnmanaged(ty.Ty, u32) = .empty;
    defer free.deinit(a);
    for (b.blocks) |block| {
        for (try lower.range(g.Statement, b.statements, block.statements)) |st| switch (st) {
            inline .storage_live, .storage_dead => |l, tag| {
                const i = @backingInt(l);
                if (lives[i].state != .dead) continue;
                const t = b.locals[i].ty;
                if (tag == .storage_dead) {
                    try free.put(a, t, lives[i].root);
                } else if (free.fetchRemove(t)) |old| lives[i].root = old.value;
            },
            else => {},
        };
    }
    return lives;
}

test "rust.code reuse an aggregate home only after its last access and storage death" {
    const native = @import("native_test.zig");
    const t = std.testing;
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
        .{ .assign = .{ .place = .of(x), .value = .{ .aggregate = .{ .kind = .{ .array = elem }, .fields = .{ .len = 2 } } } } },
        b.statements[0],
        .{ .storage_dead = x },
        .{ .storage_live = y },
        .{ .assign = .{ .place = .of(y), .value = .{ .aggregate = .{ .kind = .{ .array = elem }, .fields = .{ .start = 2, .len = 2 } } } } },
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
        for (f.insts.items(.op)) |op| if (op == .stack_alloc) {
            count += 1;
        };
        try t.expectEqual(expected, count);
        try native.runSome(ts, &b, false, 16);
        // Initialize y before reading x. Coalescing now would return y + y.
        std.mem.swap(g.Statement, &stmts[2], &stmts[4]);
        std.mem.swap(g.Statement, &stmts[3], &stmts[5]);
    }
}

test "rust.code reject frame reuse across backedges or an address escape" {
    const native = @import("native_test.zig");
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var b = try native.parse(a, "0 u64 u64 u64; 1 copy 1; 1 copy 1; 1 copy 1; 2 copy 2; 2 copy 2; goto 0");
    const stmts = try a.dupe(g.Statement, b.statements);
    b.statements = stmts;
    const x: g.Local = @fromBackingInt(1);
    const y: g.Local = @fromBackingInt(2);
    stmts[0] = .{ .storage_live = x };
    stmts[2] = .{ .storage_dead = x };
    stmts[3] = .{ .storage_live = y };
    stmts[4] = .{ .storage_dead = y };
    try std.testing.expectEqual(1, (try plan(a, &b))[2].root);
    stmts[1].assign.value = .{ .raw_ref = .{ .place = .of(x), .mutability = .mut } };
    try std.testing.expectEqual(2, (try plan(a, &b))[2].root);
    stmts[1].assign.value = .{ .use = .{ .copy = .of(x) } };
    var blocks = [_]g.BlockInfo{ b.blocks[0], b.blocks[0] };
    blocks[0].statements.len = 2;
    blocks[0].terminator = .{ .goto = @fromBackingInt(1) };
    blocks[1].statements = .{ .start = 2, .len = 3 };
    b.blocks = &blocks;
    try std.testing.expectEqual(2, (try plan(a, &b))[2].root);
}
