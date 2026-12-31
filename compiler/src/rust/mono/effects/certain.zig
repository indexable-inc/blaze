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
    const Wide = i130;

    /// How many steps `settled` goes back. A division of unsigned numbers by a constant that went through three names
    /// takes nine: the comparison with zero, the divisor, two for each name, and the constant. Each step can ask for
    /// two operands, so it is low.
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
            .binary => |y| switch (y.op) {
                // One zero is enough, whatever the other is.
                .bit_and => both: {
                    const left = try c.settled(n, i, y.lhs, depth + 1);
                    const right = try c.settled(n, i, y.rhs, depth + 1);
                    if (left == 0 or right == 0) break :both 0;
                    break :both (left orelse return null) & (right orelse return null);
                },
                .eq, .ne, .lt, .le, .gt, .ge => looks: {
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
        const int = c.integer(t) orelse return false;
        return numbers.span(int.bits, int.signed).has(value);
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
        return if (ty.floating(int.ty)) null else numbers.value(c.ts, int);
    }

    fn width(c: Certain, x: g.Operand) ?u8 {
        const t = switch (x) {
            .constant => |y| y.ty,
            .copy, .move => |y| if (y.path.len == 0) c.body.locals[@backingInt(y.local)].ty else return null,
        };
        return (c.integer(t) orelse return null).bits;
    }

    /// `t` as each target has it, so a word has the bits of the least one.
    fn integer(c: Certain, t: T) ?numbers.Integer {
        var int = numbers.integer(c.ts, t) orelse return null;
        if (t == T.prim(.usize) or t == T.prim(.isize)) int.bits = 16;
        return int;
    }
};
