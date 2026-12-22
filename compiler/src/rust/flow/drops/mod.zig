//! The builder schedules potential drops, including cleanup and overwrite.
//! Each flag belongs to a storage location. A call initializes its destination
//! only on the normal edge. A destructor consumes its value even when it unwinds.
const std = @import("std");
const g = @import("../graph.zig");
const ty = @import("../../types/ty.zig");
const Origin = @import("../../body/hir.zig").Origin;
const A = std.mem.Allocator;

pub fn elaborate(a: A, ts: ty.Types, b: *const g.Body) !g.Body {
    if (b.phase != .built) return error.ExpectedBuiltBody;
    var rewrite = false;
    var drops = false;
    for (b.blocks) |block| switch (block.terminator) {
        .false_edge, .false_unwind => rewrite = true,
        .drop => |d| {
            if (d.place.path.len != 0) return error.GapProjectedDrop;
            drops = true;
        },
        .yield => return error.GapCoroutineTransform,
        .assert, .goto, .switch_int, .return_, .unwind_resume, .unwind_terminate, .unreachable_, .call, .tail_call, .asm_ => {},
    };
    for (b.statements) |stmt| switch (stmt) {
        .ascribe, .mention, .fake_read => rewrite = true,
        .assign => |x| if (x.value == .ref) {
            if (x.value.ref.kind == .fake) return error.GapFakeBorrow;
            rewrite = true;
        },
        .set_discriminant, .storage_dead, .storage_live, .assume, .copy_nonoverlapping => {},
    };
    var out = b.*;
    out.phase = .lowered;
    out.annotations = &.{};
    if (!drops and !rewrite) return out;

    var s = Pass{ .a = a, .b = b };
    try s.blocks.resize(a, b.blocks.len);
    try s.stmts.ensureTotalCapacity(a, b.statements.len);
    try s.origins.ensureTotalCapacity(a, b.statements.len);
    for (b.blocks, 0..) |block, i| {
        const start = s.cursor();
        // The builder emits a distinct loop header, never a backedge to entry.
        if (i == 0 and drops) try s.setup(ts);
        const r = block.statements;
        for (b.statements[r.start..][0..r.len], b.statement_origins[r.start..][0..r.len]) |stmt, o| try s.statement(stmt, o);
        var term = block.terminator;
        try s.terminator(&term, block.origin);
        const span = s.since(start);
        if (drops) try s.split(&term, block);
        s.blocks.items[i] = .{ .statements = span, .terminator = term, .origin = block.origin, .cleanup = block.cleanup };
    }
    if (drops) {
        out.targets = s.targets.items;
        out.locals = s.locals.items;
    }
    out.statements = s.stmts.items;
    out.statement_origins = s.origins.items;
    out.blocks = s.blocks.items;
    return out;
}

const Pass = struct {
    a: A,
    b: *const g.Body,
    flags: []?g.Local = &.{},
    values: [2]g.Operand = undefined,
    locals: std.ArrayList(g.LocalInfo) = .empty,
    blocks: std.ArrayList(g.BlockInfo) = .empty,
    stmts: std.ArrayList(g.Statement) = .empty,
    origins: std.ArrayList(Origin) = .empty,
    targets: std.ArrayList(g.Target) = .empty,

    fn setup(s: *Pass, ts: ty.Types) !void {
        for (&s.values, 0..) |*op, i| {
            const v = try ts.make(.{ .ct_int = .{ .ty = .bool, .w0 = @intCast(i), .w1 = 0, .w2 = 0, .w3 = 0 } });
            op.* = .{ .constant = .{ .ty = .bool, .value = .{ .term = v } } };
        }
        try s.targets.appendSlice(s.a, s.b.targets);
        try s.locals.appendSlice(s.a, s.b.locals);
        s.flags = try s.a.alloc(?g.Local, s.b.locals.len);
        @memset(s.flags, null);
        for (s.b.blocks) |block| {
            if (block.terminator != .drop) continue;
            const p = block.terminator.drop.place;
            const i = @backingInt(p.local);
            if (s.flags[i] != null) continue;
            s.flags[i] = @fromBackingInt(@as(u32, @intCast(s.locals.items.len)));
            try s.locals.append(s.a, .{ .ty = .bool, .mutable = true, .origin = s.b.locals[i].origin });
            try s.set(p, i > 0 and i <= s.b.args, s.b.locals[i].origin);
        }
    }

    fn cursor(s: *const Pass) u32 {
        return @intCast(s.stmts.items.len);
    }

    fn since(s: *const Pass, start: u32) g.Range {
        return .{ .start = start, .len = s.cursor() - start };
    }

    fn emit(s: *Pass, stmt: g.Statement, o: Origin) !void {
        try s.stmts.append(s.a, stmt);
        try s.origins.append(s.a, o);
    }

    fn flag(s: *Pass, p: g.Place) !?g.Local {
        const f = s.flags[@backingInt(p.local)] orelse return null;
        if (p.path.len != 0) return error.GapPartialDropFlag;
        return f;
    }

    fn set(s: *Pass, p: g.Place, live: bool, o: Origin) !void {
        const f = try s.flag(p) orelse return;
        try s.emit(.{ .assign = .{ .place = .of(f), .value = .{ .use = s.values[@intFromBool(live)] } } }, o);
    }

    fn consume(s: *Pass, op: g.Operand, o: Origin) !void {
        if (op == .move) try s.set(op.move, false, o);
    }

    fn consumeList(s: *Pass, r: g.Range, o: Origin) !void {
        for (s.b.operands[r.start..][0..r.len]) |v| try s.consume(v, o);
    }

    fn statement(s: *Pass, stmt: g.Statement, o: Origin) !void {
        var lowered = stmt;
        switch (lowered) {
            .ascribe, .mention, .fake_read => return,
            .assign => |*x| if (x.value == .ref) {
                x.value.ref.region = .erased;
                if (x.value.ref.kind == .two_phase) x.value.ref.kind = .mutable;
            },
            .set_discriminant, .storage_live, .storage_dead, .assume, .copy_nonoverlapping => {},
        }
        try s.emit(lowered, o);
        if (s.flags.len == 0) return;
        switch (stmt) {
            .assign => |x| {
                switch (x.value) {
                    .use => |op| try s.consume(op, o),
                    inline .repeat, .cast, .unary => |v| try s.consume(v.value, o),
                    inline .checked, .unchecked, .binary => |v| {
                        try s.consume(v.lhs, o);
                        try s.consume(v.rhs, o);
                    },
                    .aggregate => |v| try s.consumeList(v.fields, o),
                    .ref, .raw_ref, .thread_local, .discriminant, .size_of, .align_of, .runtime_check => {},
                }
                try s.set(x.place, true, o);
            },
            .storage_live, .storage_dead => |l| try s.set(.of(l), false, o),
            .assume => |op| try s.consume(op, o),
            .copy_nonoverlapping => |x| {
                try s.consume(x.from, o);
                try s.consume(x.to, o);
                try s.consume(x.count, o);
            },
            .set_discriminant => |x| if (try s.flag(x.place) != null) return error.GapVariantDropFlag,
            .ascribe, .mention, .fake_read => unreachable,
        }
    }

    fn terminator(s: *Pass, t: *g.Terminator, o: Origin) !void {
        switch (t.*) {
            inline .false_edge, .false_unwind => |x| t.* = .{ .goto = x.real },
            .drop, .call, .tail_call, .switch_int, .assert, .asm_, .yield, .return_, .unreachable_, .unwind_resume, .unwind_terminate, .goto => {},
        }
        if (s.flags.len == 0) return;
        switch (t.*) {
            .switch_int => |x| try s.consume(x.value, o),
            .call => |x| {
                try s.consume(x.callee, o);
                try s.consumeList(x.args, o);
            },
            .assert => |x| try s.consume(x.cond, o),
            .asm_ => return error.GapAsmDropFlag,
            .goto, .drop, .tail_call, .return_, .unreachable_, .unwind_resume, .unwind_terminate => {},
            .false_edge, .false_unwind, .yield => unreachable,
        }
    }

    fn split(s: *Pass, t: *g.Terminator, source: g.BlockInfo) !void {
        const next: g.Block = @fromBackingInt(@as(u32, @intCast(s.blocks.items.len)));
        const start = s.cursor();
        const o = source.origin;
        var extra = source;
        if (t.* == .drop) {
            const p = t.drop.place;
            const f = (try s.flag(p)).?;
            extra.terminator = t.*;
            try s.set(p, false, o);
            const i: u32 = @intCast(s.targets.items.len);
            try s.targets.append(s.a, .{ .value = 1, .block = next });
            t.* = .{ .switch_int = .{ .value = .{ .copy = .of(f) }, .ty = .bool, .targets = .{ .start = i, .len = 1 }, .otherwise = extra.terminator.drop.target } };
        } else if (t.* == .call) {
            const dst = t.call.dest;
            const target = t.call.target orelse return;
            if (try s.flag(dst) == null) return;
            try s.set(dst, true, o);
            extra.terminator = .{ .goto = target };
            t.call.target = next;
        } else return;
        extra.statements = s.since(start);
        try s.blocks.append(s.a, extra);
    }
};

test "rust.flow drop flags clear moves before calls and initialize only on success" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const ts: ty.Types = .{ .global = try a.create(ty.Global) };
    try ts.global.init(a);

    const o: Origin = .{
        .place = .{ .buffer = @fromBackingInt(0), .node = @fromBackingInt(0) },
        .token = @fromBackingInt(0),
    };
    const def = try @import("../../ids.zig").Def.init(@fromBackingInt(0), 1);
    const f = try ts.make(.{ .fn_def = .{ .def = def, .args = .no_args } });
    const adt = try ts.make(.{ .adt = .{ .def = try .init(@fromBackingInt(0), 2), .args = .no_args } });
    const arg: g.Place = .of(@fromBackingInt(1));
    const done: g.Block = @fromBackingInt(1);
    const cleanup: g.Block = @fromBackingInt(2);
    const b: g.Body = .{
        .phase = .built,
        .owner = try .init(@fromBackingInt(0), 3),
        .args = 1,
        .locals = &.{
            .{ .ty = .unit, .mutable = true, .origin = o },
            .{ .ty = adt, .mutable = true, .origin = o },
        },
        .blocks = &.{
            .{ .origin = o, .statements = .{ .len = 1 }, .terminator = .{ .call = .{
                .callee = .{ .constant = .{ .ty = f, .value = .zero_sized } },
                .args = .{ .len = 1 },
                .dest = arg,
                .target = done,
                .unwind = .{ .cleanup = cleanup },
            } } },
            .{ .origin = o, .statements = .{}, .terminator = .{ .drop = .{
                .place = arg,
                .target = @fromBackingInt(3),
                .unwind = .resume_,
            } } },
            .{ .origin = o, .statements = .{}, .cleanup = true, .terminator = .{ .drop = .{
                .place = arg,
                .target = @fromBackingInt(4),
                .unwind = .terminate,
            } } },
            .{ .origin = o, .statements = .{ .start = 1, .len = 1 }, .terminator = .return_ },
            .{ .origin = o, .statements = .{}, .cleanup = true, .terminator = .unwind_resume },
        },
        .statements = &.{
            .{ .mention = arg },
            .{ .assign = .{ .place = .of(.ret), .value = .{ .use = .{ .constant = .{ .ty = .unit, .value = .zero_sized } } } } },
        },
        .statement_origins = &.{ o, o },
        .operands = &.{.{ .move = arg }},
        .targets = &.{},
        .promoted = &.{},
        .annotations = &.{},
        .asms = &.{},
        .projections = &.{},
    };
    const validate = @import("../validate.zig").validate;
    try validate(&b);
    const out = try elaborate(a, ts, &b);
    try validate(&out);
    try t.expectEqual(3, out.locals.len);
    try t.expectEqual(8, out.blocks.len);
    const flag_local: g.Local = @fromBackingInt(2);
    const call = out.blocks[0].terminator.call;
    try t.expectEqual(cleanup, call.unwind.cleanup);
    try t.expectEqual(done, out.blocks[@backingInt(call.target.?)].terminator.goto);
    try t.expectEqual(2, out.blocks[0].statements.len);
    for ([_]u32{ 0, 0, 5, 6, 7 }, [_]u32{ 0, 1, 0, 0, 0 }, [_]u32{ 1, 0, 1, 0, 0 }) |block, offset, value| {
        const stmt = out.statements[out.blocks[block].statements.start + offset].assign;
        try t.expectEqual(flag_local, stmt.place.local);
        try t.expectEqual(value, ts.get(stmt.value.use.constant.value.term).ct_int.w0);
    }
    for (1..3) |i| {
        const branch = out.blocks[i].terminator.switch_int;
        try t.expectEqual(flag_local, branch.value.copy.local);
        const drop = out.blocks[@backingInt(out.targets[branch.targets.start].block)];
        try t.expectEqual(i == 2, drop.cleanup);
        try t.expectEqual(branch.otherwise.?, drop.terminator.drop.target);
    }
    try t.expectEqual(g.Phase.built, b.phase);
    try t.expectEqual(1, b.blocks[0].statements.len);

    var changed = b;
    const blocks = try a.dupe(g.BlockInfo, b.blocks);
    changed.blocks = blocks;
    blocks[1].terminator.drop.place.path.len = 1;
    try t.expectError(error.GapProjectedDrop, elaborate(a, ts, &changed));
    blocks[1].terminator = .{ .yield = .{
        .value = .{ .move = arg },
        .resume_at = done,
        .resume_arg = arg,
        .on_drop = null,
    } };
    try t.expectError(error.GapCoroutineTransform, elaborate(a, ts, &changed));
}
