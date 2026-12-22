//! Scalar decision graphs. Test before binding so a failed alternative
//! cannot initialize an arm's locals.
const hir = @import("../../body/hir.zig");
const ty = @import("../../types/ty.zig");
const g = @import("../graph.zig");

const Subject = struct {
    t: ty.Ty,
    value: g.Operand,

    fn evaluate(s: anytype, e: hir.Expr) anyerror!Subject {
        const i = @backingInt(e);
        const t = s.t.expr_ty[i];
        if (s.t.adjust_at[i] != s.t.adjust_at[i + 1]) return error.GapAdjustedScrutinee;
        if (s.ts.tag(t) != .prim) return error.GapAggregatePattern;
        switch (s.ts.get(t).prim) {
            .bool, .char, .i8, .i16, .i32, .i64, .i128, .isize, .u8, .u16, .u32, .u64, .u128, .usize => {},
            .f16, .f32, .f64, .f128, .never, .str => return error.GapNonIntegerPattern,
        }
        return .{ .t = t, .value = try s.operand(e) };
    }

    fn bind(self: Subject, s: anytype, p: hir.Pat) anyerror!void {
        const i = @backingInt(p);
        if (s.h.pats[i] == .bind) try s.bind(p, self.value, s.h.pat_origins[i]);
    }

    fn compare(self: Subject, s: anytype, o: hir.Origin, op: g.BinaryOp, e: hir.Expr, yes: g.Block, no: g.Block) anyerror!void {
        const bits = try literal(s, e);
        const mark = s.active.items.len;
        const flag = try s.temp(.bool, o);
        try s.assign(flag, .{ .binary = .{ .op = op, .lhs = self.value, .rhs = try s.integer(self.t, bits) } }, o);
        const pass = try s.block();
        const fail = try s.block();
        try s.branch(.{ .copy = flag }, .bool, 1, pass, fail, o);
        s.start(pass);
        try s.deaths(mark, o);
        s.finish(.{ .goto = yes }, o);
        s.start(fail);
        try s.end(mark, o);
        s.finish(.{ .goto = no }, o);
    }

    fn decide(self: Subject, s: anytype, p: hir.Pat, yes: g.Block, no: g.Block, depth: usize) anyerror!void {
        if (depth == 128) return error.GapPatternDepth;
        const i = @backingInt(p);
        const o = s.h.pat_origins[i];
        if (s.t.pat_derefs[i].len != 0) return error.GapPatternDeref;
        switch (s.h.pats[i]) {
            .wild => s.finish(.{ .goto = yes }, o),
            .bind => |b| {
                if (depth != 0 or b.sub != .none or s.t.pat_mode[i] != .move) return error.GapNestedBinding;
                s.finish(.{ .goto = yes }, o);
            },
            .value => |e| try s.branch(self.value, self.t, try literal(s, e), yes, no, o),
            .range => |r| {
                if (r.start.unwrap()) |lo| {
                    const pass = if (r.end == .none) yes else try s.block();
                    try self.compare(s, o, .ge, lo, pass, no);
                    if (r.end != .none) s.start(pass);
                } else if (r.end == .none) return error.EmptyRangePattern;
                if (r.end.unwrap()) |hi| try self.compare(s, o, if (r.closed) .le else .lt, hi, yes, no);
            },
            .or_ => |r| {
                if (r.len == 0) return error.EmptyOrPattern;
                for (s.h.list(r), 0..) |alt, j| {
                    const miss = if (j + 1 == r.len) no else try s.block();
                    try self.decide(s, alt, yes, miss, depth + 1);
                    if (miss != no) s.start(miss);
                }
            },
            .path => return error.GapConstantPattern,
            .guard => return error.GapGuardPattern,
            .ref, .deref, .box => return error.GapPatternDeref,
            .tuple, .slice, .tuple_struct, .struct_ => return error.GapAggregatePattern,
            .rest, .never, .err => return error.InvalidScalarPattern,
        }
    }
};

fn literal(s: anytype, e: hir.Expr) !u128 {
    const node = s.h.exprs[@backingInt(e)];
    if (node != .lit) return error.GapPatternExpression;
    return switch (node.lit) {
        .int => |v| v.value,
        .byte => |v| v,
        .char => |v| v,
        .bool => |v| @intFromBool(v),
        .float, .str, .byte_str, .c_str => error.GapNonIntegerPattern,
    };
}

pub fn match(s: anytype, e: hir.Expr, d: g.Place) anyerror!void {
    const i = @backingInt(e);
    const m = s.h.exprs[i].match;
    const o = s.h.expr_origins[i];
    const mark = s.active.items.len;
    const subject = try Subject.evaluate(s, m.value);
    const join = try s.block();
    for (s.h.list(m.arms)) |arm| {
        const enter = try s.block();
        const next = try s.block();
        const arm_mark = s.active.items.len;
        try subject.decide(s, arm.pat, enter, next, 0);
        s.start(enter);
        try subject.bind(s, arm.pat);
        if (arm.guard.unwrap()) |guard| {
            const go = s.h.expr_origins[@backingInt(guard)];
            const success = try s.block();
            const failure = try s.block();
            const before = s.active.items.len;
            try s.branch(try s.operand(guard), .bool, 1, success, failure, go);
            s.start(failure);
            try s.deaths(arm_mark, go);
            s.finish(.{ .goto = next }, go);
            s.start(success);
            try s.end(before, go);
        }
        try s.into(arm.body, d);
        try s.end(arm_mark, o);
        s.finish(.{ .goto = join }, o);
        s.start(next);
    }
    // Exhaustiveness is a precondition of fault-free typed bodies.
    s.finish(.unreachable_, o);
    s.start(join);
    try s.end(mark, o);
}

pub fn condition(s: anytype, e: hir.Expr, yes: g.Block, no: g.Block) anyerror!void {
    const i = @backingInt(e);
    const o = s.h.expr_origins[i];
    const mark = s.active.items.len;
    if (s.h.exprs[i] == .let_) {
        const l = s.h.exprs[i].let_;
        const subject = try Subject.evaluate(s, l.value);
        const enter = try s.block();
        const failure = try s.block();
        try subject.decide(s, l.pat, enter, failure, 0);
        s.start(failure);
        try s.deaths(mark, o);
        s.finish(.{ .goto = no }, o);
        s.start(enter);
        try subject.bind(s, l.pat);
        s.finish(.{ .goto = yes }, o);
    } else {
        const cond = try s.operand(e);
        if (s.active.items.len == mark) return s.branch(cond, .bool, 1, yes, no, o);
        const pass = try s.block();
        const fail = try s.block();
        try s.branch(cond, .bool, 1, pass, fail, o);
        s.start(pass);
        try s.deaths(mark, o);
        s.finish(.{ .goto = yes }, o);
        s.start(fail);
        try s.end(mark, o);
        s.finish(.{ .goto = no }, o);
    }
}

pub fn letElse(s: anytype, p: hir.Pat, value: hir.Expr, other: hir.Expr, o: hir.Origin) anyerror!void {
    const mark = s.active.items.len;
    const subject = try Subject.evaluate(s, value);
    const enter = try s.block();
    const failure = try s.block();
    try subject.decide(s, p, enter, failure, 0);
    s.start(failure);
    const saved = try s.a.dupe(@TypeOf(s.active.items[0]), s.active.items[mark..]);
    try s.end(mark, o);
    try s.into(other, try s.temp(.unit, o));
    try s.end(mark, o);
    try s.active.appendSlice(s.a, saved);
    s.finish(.unreachable_, o);
    s.start(enter);
    try subject.bind(s, p);
}
