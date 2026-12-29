//! What constants decide. Assertions that no run can fail: `x / 7`, `x << 3`, `a[2]` of four. Ways that no run takes:
//! `if u32::MAX as u128 > u64::MAX as u128 { panic!() }`. A graph has them all the same, for the optimizer to drop.
const std = @import("std");
const ty = @import("../../types/ty.zig");
const g = @import("../../flow/graph.zig");
const mono = @import("../mod.zig");
const Database = @import("../../items/mod.zig").CrateDatabase;
const T = ty.Term;

pub const Certain = struct {
    q: *Database.Worker,
    ts: ty.Types,
    body: *const g.Body,

    /// The assertion at the end of block `n` always holds.
    pub fn holds(c: Certain, n: usize, x: @FieldType(g.Terminator, "assert")) !bool {
        const place = switch (x.cond) {
            .constant => return false,
            .copy, .move => |y| y,
        };
        if (place.path.len == 0) return try c.truth(n, place.local, 0) == x.expected;
        // `x << 3` gives a pair, with whether it went over.
        const rows = c.statements(n);
        var i = rows.len;
        while (i > 0) {
            i -= 1;
            if (rows[i] != .assign or rows[i].assign.place.local != place.local) continue;
            const made = rows[i].assign.value;
            if (rows[i].assign.place.path.len != 0 or made != .checked or x.expected) return false;
            if (made.checked.op != .shl and made.checked.op != .shr) return false;
            const by = try c.number(n, made.checked.rhs, 0) orelse return false;
            return by >= 0 and by < (c.width(made.checked.lhs) orelse return false);
        }
        return false;
    }

    /// The block that every run goes to from `n`. A constant may have been
    /// assigned before the first of several blocks testing a match.
    pub fn taken(c: Certain, n: usize, x: @FieldType(g.Terminator, "switch_int")) !?g.Block {
        if (x.names == .variants) return null;
        const value = try c.settled(n, c.statements(n).len, x.value, 0) orelse return null;
        // A target has the bits of its number and not the sign, so `-1` would match none.
        if (value < 0) return null;
        for (c.body.targets[x.targets.start..][0..x.targets.len]) |t| if (t.value == value) return t.block;
        return x.otherwise;
    }

    /// Holds each value of 128 bits, with a sign or without.
    const Wide = i129;

    /// What `x` is before statement `end` of block `n`.
    fn settled(c: Certain, n: usize, end: usize, x: g.Operand, depth: u8) anyerror!?Wide {
        if (depth == 8) return null;
        const place = switch (x) {
            .constant => |k| {
                const t = try c.known(k) orelse return null;
                const int = c.ts.get(t).ct_int;
                if (!isSigned(int.ty)) return bitsOf(int);
                return signed(c.ts, int) catch return null;
            },
            .copy, .move => |y| y,
        };
        if (place.path.len != 0) return null;
        const rows = c.statements(n);
        var i = end;
        const made = while (i > 0) {
            i -= 1;
            if (rows[i] != .assign or rows[i].assign.place.local != place.local) continue;
            if (rows[i].assign.place.path.len != 0) return null;
            break rows[i].assign.value;
        } else c.onlyConstant(place.local) orelse return null;
        const value: Wide = switch (made) {
            .use => |y| try c.settled(n, i, y, depth + 1) orelse return null,
            .cast => |y| cast: {
                if (y.kind != .int_to_int) return null;
                const from = try c.settled(n, i, y.value, depth + 1) orelse return null;
                break :cast if (c.fits(from, y.ty)) from else return null;
            },
            .unary => |y| not: {
                if (y.op != .not or c.body.locals[@backingInt(place.local)].ty != T.bool) return null;
                break :not 1 - (try c.settled(n, i, y.value, depth + 1) orelse return null);
            },
            .binary => |y| looks: {
                switch (y.op) {
                    .eq, .ne, .lt, .le, .gt, .ge => {},
                    else => return null,
                }
                const left = try c.settled(n, i, y.lhs, depth + 1) orelse return null;
                const right = try c.settled(n, i, y.rhs, depth + 1) orelse return null;
                break :looks @intFromBool(switch (y.op) {
                    .eq => left == right,
                    .ne => left != right,
                    .lt => left < right,
                    .le => left <= right,
                    .gt => left > right,
                    .ge => left >= right,
                    else => unreachable,
                });
            },
            else => return null,
        };
        return if (c.shared(place.local)) null else value;
    }

    /// Another name can write to `local`.
    fn shared(c: Certain, local: g.Local) bool {
        for (c.body.statements) |*s| {
            if (s.* == .assign) switch (s.assign.value) {
                inline .ref, .raw_ref => |y| if (y.place.local == local) return true,
                else => {},
            };
        }
        return false;
    }

    /// A cast to `t` leaves the number as it is.
    fn fits(c: Certain, value: Wide, t: T) bool {
        const bits = c.bitsIn(t) orelse return false;
        const one: Wide = 1;
        if (!isSigned(t)) return value >= 0 and (bits == 128 or value < one << @intCast(bits));
        const most = one << @intCast(bits - 1);
        return value >= -most and value < most;
    }

    fn statements(c: Certain, n: usize) []const g.Statement {
        const x = c.body.blocks[n].statements;
        return c.body.statements[x.start..][0..x.len];
    }

    /// What `local` has at the end of block `n`, when that block or the only assignment of the body says it.
    fn given(c: Certain, n: usize, local: g.Local) ?g.Rvalue {
        if (c.shared(local)) return null;
        const rows = c.statements(n);
        var i = rows.len;
        while (i > 0) {
            i -= 1;
            if (rows[i] == .assign and rows[i].assign.place.local == local) {
                return if (rows[i].assign.place.path.len == 0) rows[i].assign.value else null;
            }
        }
        return c.onlyConstant(local);
    }

    /// A caller also rules out writes through another name with `shared`.
    fn onlyConstant(c: Certain, local: g.Local) ?g.Rvalue {
        if (@backingInt(local) != 0 and @backingInt(local) <= c.body.args) return null;
        var only: ?g.Rvalue = null;
        for (c.body.blocks) |*b| {
            for (c.body.statements[b.statements.start..][0..b.statements.len]) |*s| {
                if (s.* != .assign) continue;
                if (s.assign.place.local != local) continue;
                if (only != null or s.assign.place.path.len != 0) return null;
                only = s.assign.value;
            }
            switch (b.terminator) {
                .call => |x| if (x.dest.local == local) return null,
                .yield => |x| if (x.resume_arg.local == local) return null,
                else => {},
            }
        }
        // Only a constant is the same in every block.
        const x = only orelse return null;
        return if (x == .use and x.use == .constant) x else null;
    }

    fn truth(c: Certain, n: usize, local: g.Local, depth: u8) anyerror!?bool {
        if (depth == 8) return null;
        const x = switch (c.given(n, local) orelse return null) {
            .use => |y| return (try c.number(n, y, depth) orelse return null) != 0,
            .binary => |y| y,
            else => return null,
        };
        if (x.op == .bit_and) {
            // One no is enough.
            const left = try c.side(n, x.lhs, depth);
            const right = try c.side(n, x.rhs, depth);
            if (left == false or right == false) return false;
            return if (left == true and right == true) true else null;
        }
        const left = try c.number(n, x.lhs, depth) orelse return null;
        const right = try c.number(n, x.rhs, depth) orelse return null;
        return switch (x.op) {
            .eq => left == right,
            .ne => left != right,
            // Lengths and indices, which have no sign.
            .lt => left < right,
            else => null,
        };
    }

    fn side(c: Certain, n: usize, x: g.Operand, depth: u8) !?bool {
        return switch (x) {
            .constant => (try c.number(n, x, depth) orelse return null) != 0,
            .copy, .move => |y| if (y.path.len == 0) try c.truth(n, y.local, depth + 1) else null,
        };
    }

    fn number(c: Certain, n: usize, x: g.Operand, depth: u8) anyerror!?i128 {
        if (depth == 8) return null;
        const k = switch (x) {
            .constant => |y| y,
            .copy, .move => |y| {
                if (y.path.len != 0) return null;
                const made = c.given(n, y.local) orelse return null;
                return if (made == .use) c.number(n, made.use, depth + 1) else null;
            },
        };
        const t = try c.known(k) orelse return null;
        // The words of one below zero are filled up or not.
        return signed(c.ts, c.ts.get(t).ct_int) catch null;
    }

    /// The number that a constant is, unless it is a float.
    fn known(c: Certain, k: g.Constant) !?T {
        const t: T = switch (k.value) {
            .term => |y| y,
            .item => |y| blk: {
                const f = c.ts.flags(y.args);
                if (y.promoted != null or f.has_param or f.has_infer) return null;
                break :blk switch (try mono.above.constant(c.q, y.def, y.args)) {
                    .value => |v| v,
                    .open, .cycle, .fault => return null,
                };
            },
            else => return null,
        };
        // The bits of a float have another order than its numbers, and two zeros are equal.
        return if (c.ts.tag(t) == .ct_int and !ty.floating(c.ts.get(t).ct_int.ty)) t else null;
    }

    fn width(c: Certain, x: g.Operand) ?u32 {
        const t = switch (x) {
            .constant => |y| y.ty,
            .copy, .move => |y| if (y.path.len == 0) c.body.locals[@backingInt(y.local)].ty else return null,
        };
        return c.bitsIn(t);
    }

    fn bitsIn(c: Certain, t: T) ?u32 {
        if (c.ts.tag(t) != .prim) return null;
        return switch (c.ts.get(t).prim) {
            .i8, .u8 => 8,
            .i16, .u16 => 16,
            .i32, .u32 => 32,
            .i64, .u64 => 64,
            .i128, .u128 => 128,
            // The least of all targets.
            .isize, .usize => 16,
            else => null,
        };
    }
};

fn isSigned(t: T) bool {
    for ([_]T{ .prim(.i8), .prim(.i16), .prim(.i32), .prim(.i64), .prim(.i128), .prim(.isize) }) |s| {
        if (t == s) return true;
    }
    return false;
}

/// A constant as a number with its sign.
pub fn signed(ts: ty.Types, n: anytype) !i128 {
    const value = bitsOf(n);
    const bits: u7 = switch (if (ty.primOf(n.ty)) |p| ty.Ty.prim(ts.fixed(p)) else n.ty) {
        ty.Ty.prim(.i8) => 8,
        ty.Ty.prim(.i16) => 16,
        ty.Ty.prim(.i32) => 32,
        ty.Ty.prim(.i64) => 64,
        ty.Ty.prim(.i128) => return @bitCast(value),
        else => return std.math.cast(i128, value) orelse error.GapWideConstant,
    };
    const shift: u7 = @intCast(@as(u8, 128) - bits);
    return @as(i128, @bitCast(value << shift)) >> shift;
}

pub fn bitsOf(n: anytype) u128 {
    return @as(u128, n.w3) << 96 | @as(u128, n.w2) << 64 | @as(u128, n.w1) << 32 | n.w0;
}
