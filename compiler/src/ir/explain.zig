//! Optional per-function log. Each worker owns its function's arena until
//! the next barrier. Only the coordinator serializes, in function order.
const std = @import("std");
const ssa = @import("ssa/mod.zig");
const A = std.mem.Allocator;
const S = []const u8;
const F = ssa.Function;
const W = std.Io.Writer;
const Id = i64;

pub const Explanation = struct {
    symbols: []const S = &.{},
    filter: S = "",
    bytes: S = "",
};

const Snapshot = struct {
    f: F,
    base: Id,
    pass: S,

    fn id(s: Snapshot, i: usize) Id {
        const n: Id = @intCast(i);
        return if (s.base < 0) -1 - n else s.base + n;
    }
};

fn identical(x: *const F, y: *const F) bool {
    if (x.insts.len != y.insts.len) return false;
    inline for (.{ .op, .ty, .lhs, .rhs, .aux }) |k| if (!std.mem.eql(@TypeOf(x.insts.items(k)[0]), x.insts.items(k), y.insts.items(k))) return false;
    inline for (.{ "blocks", "block_preds", "call_args", "phi_incomings" }) |k| if (!std.mem.eql(u8, std.mem.sliceAsBytes(@field(x, k).items), std.mem.sliceAsBytes(@field(y, k).items))) return false;
    return true;
}

pub const Trace = struct {
    arena: std.heap.ArenaAllocator = std.heap.ArenaAllocator.init(std.heap.smp_allocator),
    states: std.ArrayList(Snapshot) = .empty,
    next: Id = 0,
    enabled: bool = true,

    pub fn get(m: *const ssa.Module, i: usize) ?*Trace {
        const t = &(m.traces orelse return null)[i];
        return if (t.enabled) t else null;
    }

    pub fn record(t: *Trace, f: *const F, pass: S) A.Error!void {
        if (t.states.getLastOrNull()) |s| if (identical(&s.f, f)) return;
        const a = t.arena.allocator();
        try t.states.append(a, .{ .f = try @import("verify_packet.zig").cloneFunction(a, f), .base = t.next, .pass = pass });
        t.next += @intCast(f.insts.len);
    }

    pub fn capture(m: *const ssa.Module, pass: S) !void {
        if (m.traces == null) return;
        for (m.functions.items, 0..) |*f, i| if (get(m, i)) |t| try t.record(f, pass);
    }
};

fn json(w: *W, v: anytype) !void {
    try std.json.Stringify.value(v, .{}, w);
}
fn comma(w: *W, first: *bool) !void {
    if (!first.*) try w.writeByte(',');
    first.* = false;
}

fn operands(w: *W, s: Snapshot, i: usize) !void {
    const v = s.f.insts.get(i);
    var first = true;
    try w.writeByte('[');
    if (v.op == .phi) {
        for (s.f.phiArgsOf(i)) |inc| {
            try comma(w, &first);
            try json(w, .{ inc.block, s.id(inc.value) });
        }
    } else switch (v.op.operands()) {
        .arguments, .indirect => |kind| {
            if (kind == .indirect) {
                try comma(w, &first);
                try json(w, s.id(v.aux));
            }
            for (s.f.callArgsOf(i)) |arg| {
                try comma(w, &first);
                try json(w, s.id(arg));
            }
        },
        .none => {},
        .lhs, .pair, .triple => |kind| {
            const count: usize = if (kind == .triple) 3 else if (kind == .pair) 2 else 1;
            const fields = [_]u32{ v.lhs, v.rhs, v.aux };
            for (fields[0..count]) |arg| if (arg != ssa.NONE) {
                try comma(w, &first);
                try json(w, s.id(arg));
            };
        },
    }
    try w.writeByte(']');
}

fn inst(w: *W, s: Snapshot, i: usize) !void {
    const v = s.f.insts.get(i);
    try w.print("[{d},\"{t}\",\"{t}\",", .{ s.id(i), v.op, v.ty });
    try operands(w, s, i);
    try w.writeByte(',');
    try json(w, .{ v.lhs, v.rhs, v.aux });
    try w.writeByte(']');
}

fn graph(w: *W, s: Snapshot) !void {
    try w.writeByte('[');
    for (s.f.blocks.items, 0..) |b, k| {
        if (k != 0) try w.writeByte(',');
        try w.print("{{\"block\":{d},\"preds\":", .{k});
        try json(w, s.f.predsOf(@intCast(k)));
        try w.writeAll(",\"phis\":[");
        var i = b.inst_start + 1;
        while (i < b.inst_end and s.f.insts.items(.op)[i] == .phi) : (i += 1) {
            if (i != b.inst_start + 1) try w.writeByte(',');
            try inst(w, s, i);
        }
        try w.writeAll("],\"instructions\":[");
        const start = i;
        while (i + 1 < b.inst_end) : (i += 1) {
            if (i != start) try w.writeByte(',');
            try inst(w, s, i);
        }
        try w.writeAll("],\"terminator\":");
        try inst(w, s, b.inst_end - 1);
        try w.writeByte('}');
    }
    try w.writeByte(']');
}

fn roots(w: *W, s: Snapshot) !void {
    try w.writeByte('[');
    for (s.f.blocks.items, 0..) |b, k| {
        if (k != 0) try w.writeByte(',');
        try w.print("[{d},[", .{k});
        var first = true;
        for (b.inst_start + 1..b.inst_end) |i| {
            const op = s.f.insts.items(.op)[i];
            if (!op.isSideEffecting()) continue;
            try comma(w, &first);
            try w.print("[{d},", .{s.id(i)});
            try operands(w, s, i);
            try w.writeByte(']');
        }
        try w.writeAll("]]");
    }
    try w.writeByte(']');
}

fn transition(w: *W, x: Snapshot, y: Snapshot, first: *bool) !void {
    const unchanged = identical(&x.f, &y.f);
    for (0..@max(x.f.insts.len, y.f.insts.len)) |i| {
        const l = i < x.f.insts.len and x.f.insts.items(.op)[i] != .block;
        const r = i < y.f.insts.len and y.f.insts.items(.op)[i] != .block;
        if (!l and !r) continue;
        try comma(w, first);
        if (unchanged) try json(w, .{ x.id(i), y.id(i), .{"same"} }) else try json(w, .{ if (l) x.id(i) else null, if (r) y.id(i) else null, .{ "unknown", y.pass } });
    }
}

pub fn write(a: A, ex: *Explanation, m: *const ssa.Module, goal: S, target: S) !void {
    var out: W.Allocating = .init(a);
    const w = &out.writer;
    for (m.functions.items, 0..) |*f, i| {
        const t = Trace.get(m, i) orelse continue;
        const states = t.states.items;
        const before = states[0];
        const after = Snapshot{ .base = -1, .f = f.*, .pass = states[states.len - 1].pass };
        try w.print("{{\"version\":1,\"id\":{d},\"function\":", .{i});
        try json(w, ex.symbols[i]);
        try w.print(",\"goal\":\"{s}\",\"target\":\"{s}\",\"params\":", .{ goal, target });
        try json(w, f.signature().params);
        try w.print(",\"result\":\"{t}\",\"convention\":\"{t}\",\"calls\":[", .{ f.ret_type, f.convention });
        var seen: std.AutoHashMapUnmanaged(u32, void) = .empty;
        defer seen.deinit(a);
        var first = true;
        for (states) |s| {
            for (s.f.insts.items(.op), 0..) |op, j| {
                if (op != .call and op != .fn_ptr) continue;
                const id = s.f.insts.items(.aux)[j];
                if ((try seen.getOrPut(a, id)).found_existing) continue;
                const callee = &m.functions.items[id];
                try comma(w, &first);
                try json(w, .{ .id = id, .function = ex.symbols[id], .signature = callee.signature() });
            }
        }
        try w.writeAll("],\"before\":");
        try graph(w, before);
        try w.writeAll(",\"after\":");
        try graph(w, after);
        try w.writeAll(",\"terms\":[");
        if (states.len > 2) for (states[1 .. states.len - 1], 0..) |s, j| {
            if (j != 0) try w.writeByte(',');
            try graph(w, s);
        };
        try w.writeAll("],\"equal\":[");
        first = true;
        var prev = before;
        if (states.len > 2) for (states[1 .. states.len - 1]) |s| {
            try transition(w, prev, s, &first);
            prev = s;
        };
        try transition(w, prev, after, &first);
        try w.writeAll("],\"roots\":{\"before\":");
        try roots(w, before);
        try w.writeAll(",\"after\":");
        try roots(w, after);
        try w.writeAll("}}\n");
    }
    ex.bytes = out.written();
}
