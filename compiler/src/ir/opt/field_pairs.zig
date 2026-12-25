//! Pair independent double fields within one loop turn. Each lane keeps its
//! original operands and operation order, including every rounding point.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const halves = @import("halves.zig");
const Form = @import("loop_form.zig").Form;
const Plan = @import("rewrite.zig");
const A = std.mem.Allocator;
const Id = ssa.ValueId;
const F = ssa.Function;
const Pair = struct { low: Id, high: Id };

const Field = struct {
    base: Id,
    offset: u32,
    phi: Id,
    first: Id,
    next: Id,

    fn before(_: void, x: Field, y: Field) bool {
        if (x.base != y.base) return x.base < y.base;
        if (x.offset != y.offset) return x.offset < y.offset;
        return x.phi < y.phi;
    }

    fn beside(x: Field, y: Field, f: *const F) bool {
        if (x.base != y.base or @as(u64, x.offset) + 8 != y.offset) return false;
        const a = f.insts.get(x.next);
        const b = f.insts.get(y.next);
        return a.op == b.op and (a.lhs == x.phi) == (b.lhs == y.phi) and (a.rhs == x.phi) == (b.rhs == y.phi);
    }
};

fn packet(op: ssa.Op) ?ssa.VectorOp {
    return switch (op) {
        .fadd => .vadd_f64x2,
        .fsub => .vsub_f64x2,
        .fmul => .vmul_f64x2,
        .fdiv => .vdiv_f64x2,
        else => null,
    };
}

const Links = struct {
    // The high half has no partner of its own.
    mate: std.AutoHashMapUnmanaged(Id, Id) = .empty,
    pairs: std.ArrayList(Pair) = .empty,

    fn add(l: *Links, s: A, low: Id, high: Id) !void {
        try l.mate.putNoClobber(s, low, high);
        try l.mate.putNoClobber(s, high, ssa.NONE);
        try l.pairs.append(s, .{ .low = low, .high = high });
    }

    fn matches(l: *const Links, low: Id, high: Id) bool {
        return low == high or l.mate.get(low) == high;
    }
};

pub const Draft = struct {
    head: ssa.BlockId,
    entry: ssa.BlockId,
    latch: ssa.BlockId,
    read_fields: Id,
    fields: []const Field,
    arithmetic: []const Pair,

    pub fn choose(s: A, f: *const F, form: *const Form) !?Draft {
        if (form.refused != null or form.blocks.len != 2 or form.vectors) return null;
        const preds = f.predsOf(form.head);
        const latch = form.blocks[1];
        if (preds.len != 2 or (preds[0] != latch and preds[1] != latch)) return null;
        const entry = preds[@intFromBool(preds[0] == latch)];
        if (form.has(entry)) return null;
        const body = f.blocks.items[latch];
        const ops = f.insts.items(.op);
        const tys = f.insts.items(.ty);
        var fields: std.ArrayList(Field) = .empty;
        var p = f.blocks.items[form.head].inst_start + 1;
        while (ops[p] == .phi) : (p += 1) {
            if (tys[p] != .f64) continue;
            const args = f.phiArgsOf(p);
            const k = @intFromBool(args[0].block == entry);
            const first = args[1 - k].value;
            const next = args[k].value;
            if (next <= body.inst_start or next >= body.inst_end or packet(ops[next]) == null) continue;
            const source = if (ops[first] == .reinterpret) f.insts.items(.lhs)[first] else first;
            const load = f.insts.get(source);
            if (load.op != .load64) continue;
            try fields.append(s, .{ .base = load.lhs, .offset = load.rhs, .phi = p, .first = first, .next = next });
        }
        if (fields.items.len < 2) return null;
        std.mem.sortUnstable(Field, fields.items, {}, Field.before);
        var l: Links = .{};
        var used: usize = 0;
        var n: usize = 0;
        while (n + 1 < fields.items.len) : (n += 1) {
            const x = fields.items[n];
            const y = fields.items[n + 1];
            if (!x.beside(y, f)) continue;
            try l.add(s, x.phi, y.phi);
            fields.items[used..][0..2].* = .{ x, y };
            used += 2;
            n += 1;
        }
        if (used == 0) return null;
        // Both operands are already in the right lanes or are the same
        // scalar. A window bounds the search for the second instruction.
        var i = body.inst_start + 1;
        while (i < body.inst_end) : (i += 1) {
            if (tys[i] != .f64 or packet(ops[i]) == null or l.mate.contains(i)) continue;
            const x = f.insts.get(i);
            var j = i + 1;
            while (j < @min(body.inst_end, i + 32)) : (j += 1) {
                if (ops[j] != x.op or tys[j] != .f64 or l.mate.contains(j)) continue;
                const y = f.insts.get(j);
                if (x.lhs == y.lhs and x.rhs == y.rhs) continue;
                if (!l.matches(x.lhs, y.lhs) or !l.matches(x.rhs, y.rhs)) continue;
                try l.add(s, i, j);
                break;
            }
        }
        // Every pair must come back intact on the next turn.
        n = 0;
        while (n < used) : (n += 2) {
            if (l.mate.get(fields.items[n].next) != fields.items[n + 1].next) return null;
        }
        const arithmetic = l.pairs.items[used / 2 ..];
        if (arithmetic.len <= used / 2) return null;
        const read = exitOnly(f, form, l, arithmetic) orelse p;
        return .{
            .head = form.head,
            .entry = entry,
            .latch = latch,
            .read_fields = read,
            .fields = fields.items[0..used],
            .arithmetic = arithmetic,
        };
    }

    /// Keep the fields together until the exit if every use in the loop
    /// takes both lanes. The exit must dominate every remaining read.
    fn exitOnly(f: *const F, form: *const Form, links: Links, arithmetic: []const Pair) ?Id {
        if (form.exits.len != 1) return null;
        const exit = form.exits[0].to;
        const first = f.blocks.items[exit].inst_start + 1;
        const ops = f.insts.items(.op);
        if (f.predsOf(exit).len != 1 or ops[first] == .phi) return null;
        for (arithmetic) |pair| {
            const x = f.insts.get(pair.low);
            const y = f.insts.get(pair.high);
            // A broadcast still reads one scalar.
            if (x.lhs == y.lhs and ops[x.lhs] == .phi and links.mate.contains(x.lhs)) return null;
            if (x.rhs == y.rhs and ops[x.rhs] == .phi and links.mate.contains(x.rhs)) return null;
        }
        for (form.blocks) |block| {
            const info = f.blocks.items[block];
            for (info.inst_start + 1..info.inst_end) |i| {
                if (links.mate.contains(@intCast(i))) continue;
                var it = f.operands(i);
                while (it.next()) |arg| {
                    if (links.mate.contains(arg.value) and ops[arg.value] == .phi) return null;
                }
            }
        }
        return first;
    }

    const Values = std.AutoHashMapUnmanaged(Id, Id);

    fn bits(plan: *Plan, x: Id) !Id {
        return plan.emit(.{ .op = .reinterpret, .ty = .u64, .lhs = x });
    }

    fn input(values: Values, plan: *Plan, low: Id, high: Id) !Id {
        if (low == high) return halves.unary(plan, .vsplat64, low);
        return values.get(low).?;
    }

    fn project(plan: *Plan, pair: Pair, vector: Id, before: Id) !void {
        const lo = try halves.unary(plan, .vword0, vector);
        const hi = try halves.unary(plan, .vword1, vector);
        const x = try plan.emit(.{ .op = .reinterpret, .ty = .f64, .lhs = lo });
        const y = try plan.emit(.{ .op = .reinterpret, .ty = .f64, .lhs = hi });
        try plan.stage(before, .insert);
        try plan.replace(pair.low, x);
        try plan.replace(pair.high, y);
    }

    pub fn carry(d: Draft, a: A, f: *F, plan: *Plan) !void {
        var values: Values = .empty;
        const start = f.phi_incomings.items.len;
        try f.phi_incomings.ensureUnusedCapacity(a, d.fields.len);
        var n: usize = 0;
        while (n < d.fields.len) : (n += 2) {
            const x = d.fields[n];
            const y = d.fields[n + 1];
            const initial = try halves.binary(plan, .vwords, try bits(plan, x.first), try bits(plan, y.first));
            try plan.stage(f.blocks.items[d.entry].inst_end - 1, .insert);
            const index: Id = @intCast(start + n);
            const v = try plan.emit(.{ .op = .phi, .ty = .f64x2, .lhs = index, .rhs = 2, .aux = d.head });
            try plan.stage(f.blocks.items[d.head].inst_start + 1, .insert);
            try values.putNoClobber(plan.a, x.phi, v);
            try project(plan, .{ .low = x.phi, .high = y.phi }, v, d.read_fields);
            f.phi_incomings.appendAssumeCapacity(.{ .block = d.entry, .value = initial });
            f.phi_incomings.appendAssumeCapacity(.{ .block = d.latch, .value = ssa.NONE });
        }
        for (d.arithmetic) |pair| {
            const x = f.insts.get(pair.low);
            const y = f.insts.get(pair.high);
            const left = try input(values, plan, x.lhs, y.lhs);
            const right = try input(values, plan, x.rhs, y.rhs);
            const v = try halves.binary(plan, packet(x.op).?, left, right);
            try values.putNoClobber(plan.a, pair.low, v);
            try project(plan, pair, v, pair.low);
        }
        n = 0;
        while (n < d.fields.len) : (n += 2) {
            f.phi_incomings.items[start + n + 1].value = values.get(d.fields[n].next).?;
        }
    }
};
