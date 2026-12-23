//! Assertions that no run can fail, since constants decide them: `x / 7`, `x << 3`, `a[2]` of four. A graph has them all
//! the same, for the optimizer to drop.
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

    fn statements(c: Certain, n: usize) []const g.Statement {
        const x = c.body.blocks[n].statements;
        return c.body.statements[x.start..][0..x.len];
    }

    /// What `local` has at the end of block `n`, when that block or the only assignment of the body says it.
    fn given(c: Certain, n: usize, local: g.Local) ?g.Rvalue {
        // Another name can write to it.
        for (c.body.statements) |*s| if (s.* == .assign) switch (s.assign.value) {
            inline .ref, .raw_ref => |y| if (y.place.local == local) return null,
            else => {},
        };
        const rows = c.statements(n);
        var i = rows.len;
        while (i > 0) {
            i -= 1;
            if (rows[i] == .assign and rows[i].assign.place.local == local) return if (rows[i].assign.place.path.len == 0) rows[i].assign.value else null;
        }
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
        // The words of one below zero are filled up or not.
        return signed(c.ts.get(t).ct_int) catch null;
    }

    fn width(c: Certain, x: g.Operand) ?u32 {
        const t = switch (x) {
            .constant => |y| y.ty,
            .copy, .move => |y| if (y.path.len == 0) c.body.locals[@backingInt(y.local)].ty else return null,
        };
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

/// A constant as a number with its sign.
pub fn signed(n: anytype) !i128 {
    const value = bitsOf(n);
    const bits: u7 = switch (n.ty) {
        ty.Ty.prim(.i8) => 8,
        ty.Ty.prim(.i16) => 16,
        ty.Ty.prim(.i32) => 32,
        ty.Ty.prim(.i64), ty.Ty.prim(.isize) => 64,
        ty.Ty.prim(.i128) => return @bitCast(value),
        else => return std.math.cast(i128, value) orelse error.GapWideConstant,
    };
    const shift: u7 = @intCast(@as(u8, 128) - bits);
    return @as(i128, @bitCast(value << shift)) >> shift;
}

pub fn bitsOf(n: anytype) u128 {
    return @as(u128, n.w3) << 96 | @as(u128, n.w2) << 64 | @as(u128, n.w1) << 32 | n.w0;
}
