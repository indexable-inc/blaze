//! What constants decide. Assertions that no run can fail: `x / 7`, `x << 3`, `a[2]` of four. Ways that no run takes:
//! `if u32::MAX as u128 > u64::MAX as u128 { panic!() }`. A graph has them all the same, for the optimizer to drop.
const ty = @import("../../types/ty.zig");
const numbers = @import("../../types/numbers.zig");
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
        const cond = try c.settled(n, c.statements(n).len, x.cond, 0) orelse return false;
        return (cond != 0) == x.expected;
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

    /// How many steps `settled` goes back. A division by a constant that went through three names takes nine: the
    /// comparison with zero, the divisor, two for each name, and the constant. Each step can ask for two operands, so
    /// it is low.
    const steps_max = 9;

    /// What `x` is before statement `end` of block `n`.
    fn settled(c: Certain, n: usize, end: usize, x: g.Operand, depth: u8) anyerror!?Wide {
        if (depth == steps_max) return null;
        const place = switch (x) {
            .constant => |k| return c.known(k),
            .copy, .move => |y| y,
        };
        const flag = c.isFlag(place);
        if (place.path.len != 0 and !flag) return null;
        const rows = c.statements(n);
        var i = end;
        const made = while (i > 0) {
            i -= 1;
            if (rows[i] != .assign or rows[i].assign.place.local != place.local) continue;
            if (rows[i].assign.place.path.len != 0) return null;
            break rows[i].assign.value;
        } else c.onlyConstant(place.local) orelse return null;
        if (flag != (made == .checked)) return null;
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
                    .eq, .ne, .lt, .le, .gt, .ge, .bit_and => {},
                    else => return null,
                }
                const one = try c.settled(n, i, y.lhs, depth + 1);
                const other = try c.settled(n, i, y.rhs, depth + 1);
                // One zero is enough, whatever the other is.
                if (y.op == .bit_and and (one == 0 or other == 0)) break :looks 0;
                const left = one orelse return null;
                const right = other orelse return null;
                break :looks switch (y.op) {
                    .eq => @intFromBool(left == right),
                    .ne => @intFromBool(left != right),
                    .lt => @intFromBool(left < right),
                    .le => @intFromBool(left <= right),
                    .gt => @intFromBool(left > right),
                    .ge => @intFromBool(left >= right),
                    .bit_and => left & right,
                    else => unreachable,
                };
            },
            // Whether `x << 3` went over. What it gives is not known here, nor whether `x + 1` goes over.
            .checked => |y| over: {
                if (y.op != .shl and y.op != .shr) return null;
                const by = try c.settled(n, i, y.rhs, depth + 1) orelse return null;
                if (by < 0 or by >= (c.width(y.lhs) orelse return null)) return null;
                break :over 0;
            },
            else => return null,
        };
        return if (c.shared(place.local)) null else value;
    }

    /// The second half of what a checked operation gives: whether it went over.
    fn isFlag(c: Certain, x: g.Place) bool {
        const steps = c.body.projection(x);
        return steps.len == 1 and steps[0] == .field and steps[0].field.index == 1;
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

    /// The number that a constant is, unless it is a float.
    fn known(c: Certain, k: g.Constant) !?Wide {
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
        if (c.ts.tag(t) != .ct_int) return null;
        const int = c.ts.get(t).ct_int;
        // The bits of a float have another order than its numbers, and two zeros are equal.
        if (ty.floating(int.ty)) return null;
        const bits = bitsOf(int);
        return @intCast((numbers.integer(c.ts, int.ty) orelse return bits).wrapped(bits, false));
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

pub fn bitsOf(n: anytype) u128 {
    return @as(u128, n.w3) << 96 | @as(u128, n.w2) << 64 | @as(u128, n.w1) << 32 | n.w0;
}
