//! The loops of a function as text, for `lab --loops`: what the form reads, and in which other way the turns could run.
//! A line that starts with `L` is a loop, by the number of its head, and one with `B` a block with its place in the
//! code. What follows a `|` is for people.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const loop_form = @import("loop_form.zig");
const loop_plan = @import("loop_plan.zig");
const Wanted = @import("wanted.zig").Wanted;
const A = std.mem.Allocator;
const W = std.Io.Writer;
const Id = ssa.ValueId;
const NONE = ssa.NONE;

/// `starts` has the first word of each block, and the end of the last one.
pub fn write(w: *W, a: A, f: *const ssa.Function, callees: ssa.CalleeFacts, starts: []const u32) !void {
    std.debug.assert(starts.len == f.blocks.items.len + 1);
    const r = try loop_form.Reader.init(a, f, callees) orelse {
        for (0..f.blocks.items.len) |b| try w.print("B\t{d}\t{d}\t{d}\t-\n", .{ b, starts[b], starts[b + 1] });
        return;
    };
    for (0..f.blocks.items.len) |b| {
        try w.print("B\t{d}\t{d}\t{d}\t", .{ b, starts[b], starts[b + 1] });
        if (r.around(@intCast(b))) |h| try w.print("{d}\n", .{h}) else try w.writeAll("-\n");
    }
    const order = try a.alloc(ssa.BlockId, r.tree.rpo_order.len);
    for (r.tree.rpo_order) |b| order[r.tree.tin[b]] = b;
    const wanted = try Wanted.of(f, order, a);
    for (try r.heads()) |h| {
        const form = try r.form(h);
        const plan = try loop_plan.of(r, &form, &wanted);
        try w.print("L\t{d}\t{s}\t{t}\t{s}\t{s}\t{d}\t{d}\t{d}\t", .{
            h,
            if (form.refused) |no| @tagName(no.why) else "read",
            plan.way,
            if (plan.why) |why| @tagName(why) else "-",
            if (plan.pays()) "pays" else "no",
            plan.turns,
            plan.old,
            plan.new,
        });
        var any = false;
        inline for (comptime std.meta.fieldNames(loop_plan.Needs)) |name| {
            if (@field(plan.needs, name)) {
                if (any) try w.writeByte(',');
                any = true;
                try w.writeAll(name);
            }
        }
        if (!any) try w.writeByte('-');
        try w.print("\t{d}\t{d}\n", .{ form.blocks.len, form.insts });
        const t: Text = .{ .w = w, .f = f, .form = &form };
        try t.all(plan);
        if (form.refused == null) {
            if (try @import("loop_lanes.zig").refusal(a, r, &form)) |why| try w.print("| no lanes: {t}\n", .{why});
        }
    }
}

const Text = struct {
    w: *W,
    f: *const ssa.Function,
    form: *const loop_form.Form,

    fn all(t: Text, plan: loop_plan.Plan) !void {
        const w = t.w;
        const form = t.form;
        try w.writeAll("| blocks");
        for (form.blocks) |b| try w.print(" b{d}", .{b});
        if (form.forks + form.steady != 0) {
            try w.print(", {d} forks and {d} that never change", .{ form.forks, form.steady });
        }
        try w.writeByte('\n');
        if (form.refused) |no| {
            try w.print("| refused: {t}", .{no.why});
            if (no.at != NONE) try t.value(no.at);
            try w.writeByte('\n');
            return;
        }
        for (form.counters) |c| {
            try w.print("| counts %{d} from ", .{c.phi});
            try t.sum(c.from);
            try t.step(c.step);
            try w.writeByte('\n');
        }
        for (form.carried) |c| {
            try w.print("| carries %{d}: {t}{s}{s}{s}\n", .{
                c.phi,
                c.kind,
                if (c.sometimes) " in some turns" else "",
                if (c.running) ", read in each turn" else "",
                if (c.checked) ", checked" else "",
            });
        }
        for (form.accesses, 0..) |x, k| {
            try w.print("| {s} {d}: {d} bytes, {t}", .{ if (x.write) "write" else "read", k, x.width, x.how });
            if (x.reach) |n| try w.print(" within {d}", .{n});
            if (x.below) |v| try w.print(" below %{d}", .{v});
            if (!x.always) try w.writeAll(" in some turns");
            if (x.object != NONE) try w.print(", of %{d} {t}", .{ x.object, t.f.insts.items(.op)[x.object] });
            try w.writeAll(", at ");
            try t.sum(x.place);
            try w.writeByte('\n');
        }
        for (form.pairs) |p| {
            if (p.how != .apart or p.within) {
                try w.print("| write {d} and {d}: {t}", .{ p.write, p.other, p.how });
                if (p.how == .later) try w.print(" by {d} turns", .{p.turns});
                if (p.within) try w.writeAll(", and in the turn itself");
                try w.writeByte('\n');
            }
        }
        for (form.exits) |e| {
            try w.print("| leaves b{d} to b{d}{s}{s}, asks", .{
                e.from,                             e.to,
                if (e.panics) " and stops" else "", if (e.always) "" else " in some turns",
            });
            inline for (comptime std.meta.fieldNames(loop_form.Exit.Asks)) |name| {
                if (@field(e.asks, name)) try w.print(" {s}", .{name});
            }
            try t.value(e.cond);
            try w.writeByte('\n');
        }
        try w.print("| {t}", .{plan.way});
        if (plan.why) |why| {
            try w.print(", since {t}", .{why});
            if (plan.at != NONE) try t.value(plan.at);
        }
        try w.writeByte('\n');
    }

    fn value(t: Text, v: Id) !void {
        const x = t.f.insts.get(v);
        try t.w.print(" %{d} {t}", .{ v, x.op });
        if (x.op == .call) try t.w.print(" f{d}", .{x.aux});
        if (!x.op.isCompare()) return;
        for ([_]Id{ x.lhs, x.rhs }, 0..) |side, k| {
            try t.w.writeAll(if (k == 0) " (" else ", ");
            try t.sum(t.form.sums.get(side) orelse .of(side));
        }
        try t.w.writeByte(')');
    }

    fn sum(t: Text, s: loop_form.Sum) !void {
        const w = t.w;
        var any = false;
        for (s.list()) |p| {
            if (any) try w.writeAll(" + ");
            any = true;
            try w.print("%{d}", .{p.value});
            if (p.times != 1) try w.print(" * {d}", .{@as(i64, @bitCast(p.times))});
        }
        if (s.at != 0 or !any) try w.print("{s}{d}", .{ if (any) " + " else "", @as(i64, @bitCast(s.at)) });
        try t.step(s.turn);
    }

    fn step(t: Text, s: loop_form.Step) !void {
        if (s.none()) return;
        try t.w.writeAll(" + turn * (");
        if (s.at != 0 or s.by == null) try t.w.print("{d}", .{@as(i64, @bitCast(s.at))});
        if (s.by) |p| {
            try t.w.print("{s}%{d} * {d}", .{ if (s.at != 0) " + " else "", p.value, @as(i64, @bitCast(p.times)) });
        }
        try t.w.writeByte(')');
    }
};
