//! Optional per-function log. Each worker owns its function's arena until
//! the next barrier. Only the coordinator serializes, in function order.
const std = @import("std");
const ssa = @import("ssa/mod.zig");
const A = std.mem.Allocator;
const S = []const u8;
const F = ssa.Function;
const W = std.Io.Writer;
const ArrayList = std.ArrayList;
const mem = std.mem;

const unknown = "unknown";
const same = "same";
const scalar_kind = "scalar";
const Id = i64;

pub const Explanation = struct {
    pub const Span = ssa.DataSpan(S, "");
    entry: ssa.FnId = 0,
    spans: []const Span = &.{},
    libraries: []const S = &.{},
    functions_at: usize = 0,

    symbols: []const S = &.{},
    filter: S = "",
    bytes: S = "",

    pub fn functions(ex: Explanation) S {
        return ex.bytes[ex.functions_at..];
    }
};

const Snapshot = struct {
    f: F,
    base: Id,
    pass: S,
    scalar: ?Scalar = null,
    extra: usize = 0,
    compacted: bool = false,
    remap: []const u32 = &.{},
    blocks: []const u32 = &.{},

    fn id(s: Snapshot, i: usize) Id {
        const n: Id = @intCast(i);
        return if (s.base < 0) -1 - n else s.base + n;
    }
};

fn identical(x: *const F, y: *const F) bool {
    if (x.insts.len != y.insts.len) return false;
    inline for (.{ .op, .ty, .lhs, .rhs, .aux }) |k| {
        if (!mem.eql(@TypeOf(x.insts.items(k)[0]), x.insts.items(k), y.insts.items(k))) return false;
    }
    inline for (.{ "blocks", "block_preds", "call_args", "phi_incomings" }) |k| {
        if (!mem.eql(u8, mem.sliceAsBytes(@field(x, k).items), mem.sliceAsBytes(@field(y, k).items))) return false;
    }
    return true;
}

pub const Rule = struct {
    text: S,
    x: u32,
    y: u32,
    flag: bool,
    a: ?u64,
    b: ?u64,
    c: ?u64,

    fn emit(r: Rule, w: *W, s: Snapshot) !void {
        try json(w, .{ "rule", r.text, .{
            .x = if (r.x != ssa.NONE and !r.flag) s.id(r.x) else null,
            .f = if (r.flag) s.id(r.x) else null,
            .y = if (r.y != ssa.NONE) s.id(r.y) else null,
            .A = r.a,
            .B = r.b,
            .C = r.c,
        } });
    }
};

pub const Scalar = struct {
    a: A,
    order: ArrayList(u32) = .empty,
    events: ArrayList(Event) = .empty,
    canonical: []const u32 = &.{},
    const Event = struct { i: u32, from: ssa.Inst, proof: ?Rule, alias: ?u32 };

    pub fn rule(log: *Scalar, i: u32, from: ssa.Inst, proof: ?Rule, alias: ?u32) !void {
        try log.events.append(log.a, .{ .i = i, .from = from, .proof = proof, .alias = alias });
    }

    /// `added` is what the pass put in, with ids after the last instruction.
    pub fn finish(log: *Scalar, t: *Trace, f: *const F, added: anytype, canonical: []const u32) !void {
        const n = f.insts.len;
        const prev = t.states.items.len;
        try t.record(f, scalar_kind);
        if (prev == t.states.items.len) {
            for (canonical[0..n], 0..) |v, i| {
                if (v != i) break;
            } else if (added.len == 0 and log.events.items.len == 0) return;
            try t.append(f, scalar_kind);
        }
        const s = &t.states.items[t.states.items.len - 1];
        log.canonical = try log.a.dupe(u32, canonical[0..n]);
        s.scalar = log.*;
        s.extra = n;
        for (added) |x| try s.f.insts.append(log.a, x.inst);
        for (log.events.items) |ev| try s.f.insts.append(log.a, ev.from);
        t.next += @intCast(added.len + log.events.items.len);
    }

    fn emit(log: Scalar, w: *W, x: Snapshot, y: Snapshot, first: *bool) !void {
        var k: usize = 0;
        const base = y.f.insts.len - log.events.items.len;
        for (log.order.items) |i| {
            const from = x.f.insts.get(i);
            const to = y.f.insts.get(i);
            var left = x.id(i);
            const start = k;
            while (k < log.events.items.len and log.events.items[k].i == i) k += 1;
            const memory = from.op.accessWidth() != 0 or from.op == .nop;
            if (memory and (!std.meta.eql(from, to) or log.canonical[i] != i)) {
                try comma(w, first);
                try json(w, .{ left, y.id(i), .{ unknown, "memory" } });
                if (log.canonical[i] != i) {
                    try comma(w, first);
                    try json(w, .{ y.id(i), y.id(log.canonical[i]), .{ unknown, "memory" } });
                }
                continue;
            }
            var alias = false;
            if (start != k) {
                try comma(w, first);
                try json(w, .{ left, y.id(base + start), .{same} });
                for (start..k) |j| {
                    const ev = log.events.items[j];
                    left = y.id(base + j);
                    const right = if (ev.alias) |v| y.id(v) else if (j + 1 < k) y.id(base + j + 1) else y.id(i);
                    try comma(w, first);
                    try w.print("[{d},{d},", .{ left, right });
                    if (ev.proof) |proof| try proof.emit(w, y) else try json(w, .{ unknown, scalar_kind });
                    try w.writeByte(']');
                    if (ev.alias != null) {
                        try comma(w, first);
                        try json(w, .{ left, y.id(i), .{same} });
                        alias = true;
                    }
                }
            } else {
                try comma(w, first);
                if (from.op == to.op) {
                    try json(w, .{ left, y.id(i), .{same} });
                } else if (to.op == .const_u64 and from.op.isPureValue()) {
                    try json(w, .{ left, y.id(i), .{"fold"} });
                } else {
                    try json(w, .{ left, y.id(i), .{ unknown, scalar_kind } });
                }
            }
            if (log.canonical[i] != i and !alias) {
                const v = log.canonical[i];
                try comma(w, first);
                if (from.op == .phi) {
                    try json(w, .{ y.id(i), y.id(v), .{"phi"} });
                } else if (from.op == .copy or std.meta.eql(to, y.f.insts.get(v))) {
                    try json(w, .{ y.id(i), y.id(v), .{same} });
                } else {
                    try json(w, .{ y.id(i), y.id(v), .{ unknown, scalar_kind } });
                }
            }
        }
    }
};

const Site = struct {
    stage: usize,
    callee: u32,
    site: usize,
    body: F,
    start: usize,
    end: usize,
    result: u32,
    known: bool,
};

pub const Trace = struct {
    pub fn insert(
        t: *Trace,
        m: *const ssa.Module,
        callee: u32,
        site: usize,
        f: *const F,
        start: usize,
        end: usize,
        result: u32,
        linear: bool,
    ) !void {
        const a = t.arena.allocator();
        const orig = m.traces.?[callee].original;
        try t.sites.append(a, .{
            .stage = t.states.items.len,
            .callee = callee,
            .site = site,
            .body = try f.clone(a),
            .start = start,
            .end = end,
            .result = result,
            .known = linear and orig != null and identical(orig.?, f),
        });
    }

    pub fn mapped(t: *Trace, f: *const F, map: []const u32, blocks: []const u32, pass: S) !void {
        try t.append(f, pass);
        const s = &t.states.items[t.states.items.len - 1];
        const a = t.arena.allocator();
        s.remap = try a.dupe(u32, map);
        s.blocks = try a.dupe(u32, blocks);
    }

    arena: std.heap.ArenaAllocator = std.heap.ArenaAllocator.init(std.heap.smp_allocator),
    states: ArrayList(Snapshot) = .empty,
    next: Id = 0,
    original: ?*const F = null,
    sites: ArrayList(Site) = .empty,
    /// The last word on each function that the inliner left a call to.
    refused: std.array_hash_map.Auto(u32, Refused) = .empty,
    /// Whole-program devirtualization decisions on virtual call sites in this function.
    devirt: ArrayList(DevirtEvent) = .empty,
    /// What became of the calls to this function, if its source says `inline(always)` or `inline(never)`.
    asked: struct { decisions: usize = 0, changed: usize = 0 } = .{},
    enabled: bool = true,
    length: usize = 0,
    /// The code generator writes the loops of the function here, as text (`opt/loop_text.zig`).
    loops: ?struct { callees: ssa.CalleeFacts = &.{}, text: S = "" } = null,
    machine: S = "",
    lowered: ?F = null,

    const Refused = struct { why: S, cost: usize, limit: usize };

    pub const DevirtEvent = struct {
        site: u32,
        kind: enum { direct, guarded, kept },
        targets: u32,
        reason: ssa.Devirt.OpenReason,
    };

    pub fn recordDevirt(t: *Trace, event: DevirtEvent) !void {
        try t.devirt.append(t.arena.allocator(), event);
    }

    /// `why` lives as long as the program.
    pub fn refuse(t: *Trace, callee: u32, why: S, cost: usize, limit: usize) !void {
        try t.refused.put(t.arena.allocator(), callee, .{ .why = why, .cost = cost, .limit = limit });
    }

    pub fn lower(t: *Trace, f: *const F) !void {
        t.lowered = try f.clone(t.arena.allocator());
    }

    pub fn get(m: *const ssa.Module, i: usize) ?*Trace {
        return at(m.traces, i);
    }

    /// For the code generator, which may be asked for the loops alone.
    pub fn code(m: *const ssa.Module, i: usize) ?*Trace {
        const t = &(m.traces orelse return null)[i];
        return if (t.enabled or t.loops != null) t else null;
    }

    pub fn at(traces: ?[]Trace, i: usize) ?*Trace {
        const t = &(traces orelse return null)[i];
        return if (t.enabled) t else null;
    }

    // The last snapshot is the next pass's input. Compare even when
    // a pass reports no change. Without a proof or map, transition
    // emits unknowns for the entire uncovered change.
    pub fn record(t: *Trace, f: *const F, pass: S) A.Error!void {
        if (t.states.getLastOrNull()) |s| if (identical(&s.f, f)) return;
        try t.append(f, pass);
    }

    fn append(t: *Trace, f: *const F, pass: S) !void {
        const a = t.arena.allocator();
        try t.states.append(a, .{ .f = try f.clone(a), .base = t.next, .pass = pass });
        t.next += @intCast(f.insts.len);
    }

    pub fn compact(t: *Trace, f: *const F, remap: []const u32, blocks: []const u32) !void {
        const n = t.states.items.len;
        try t.record(f, "dce");
        if (n == t.states.items.len) return;
        const s = &t.states.items[n];
        s.compacted = true;
        const a = t.arena.allocator();
        s.remap = try a.dupe(u32, remap);
        s.blocks = try a.dupe(u32, blocks);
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
            for (fields[0..count]) |arg| {
                if (arg != ssa.NONE) {
                    try comma(w, &first);
                    try json(w, s.id(arg));
                }
            }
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

fn leaf(m: *const ssa.Module, id: u32) ?*const F {
    const f = m.traces.?[id].original orelse return null;
    if (f.insts.len == 0) return null;
    for (f.insts.items(.op)) |op| if (op == .call or op == .call_indirect) return null;
    return f;
}

fn transition(
    w: *W,
    x: Snapshot,
    y: Snapshot,
    first: *bool,
    sites: []const Site,
    stage: usize,
    m: *const ssa.Module,
) !void {
    if (mem.eql(u8, y.pass, "unwind")) {
        for (x.f.insts.items(.op), 0..) |op, i| {
            if (op == .block) continue;
            try comma(w, first);
            if (op == .unwind and y.f.insts.items(.op)[i] == .jump) {
                const callee = x.f.insts.items(.aux)[i - 1];
                if (leaf(m, callee) != null) {
                    try json(w, .{ x.id(i), y.id(i), .{ "no_unwind", callee } });
                } else {
                    try json(w, .{ x.id(i), y.id(i), .{ unknown, "unwind" } });
                }
            } else try json(w, .{ x.id(i), y.id(i), .{same} });
        }
        return;
    }
    if (mem.eql(u8, y.pass, "inline") and sites.len != 0) {
        var j: usize = 0;
        while (j < sites.len and sites[j].stage < stage) j += 1;
        if (j < sites.len and sites[j].stage == stage) {
            for (x.f.insts.items(.op), 0..) |op, i| {
                if (op == .block) continue;
                try comma(w, first);
                if (j < sites.len and sites[j].stage == stage and sites[j].site == i) {
                    const site = sites[j];
                    const result = if (site.result == ssa.NONE) null else y.id(site.result);
                    if (site.known) {
                        try json(w, .{ x.id(i), result, .{ "inline", j } });
                    } else {
                        try json(w, .{ x.id(i), result, .{ unknown, "inline" } });
                    }
                    j += 1;
                } else try json(w, .{ x.id(i), y.id(if (y.remap.len == 0) i else y.remap[i]), .{same} });
            }
            return;
        }
    }
    const cfg = mem.eql(u8, y.pass, "cfg") or mem.eql(u8, y.pass, "join");
    if (y.compacted or cfg) {
        const count = if (y.remap.len == 0) y.f.insts.len else y.remap.len;
        // Constants materialised during the walk have high local IDs,
        // even though their new entry slots precede their consumers.
        const split = if (x.scalar != null) @min(count, x.extra) else count;
        for (0..count) |k| {
            const i = if (k < count - split) split + k else k - (count - split);
            const op = x.f.insts.items(.op)[i];
            if (op == .block) continue;
            const dst = if (y.remap.len == 0) i else y.remap[i];
            if (dst == ssa.NONE) {
                if (!cfg and op.isSideEffecting()) {
                    try comma(w, first);
                    try json(w, .{ x.id(i), null, .{ unknown, if (op == .call) "effects" else "memory" } });
                }
                continue;
            }
            try comma(w, first);
            if (cfg and (op.isTerminator() or op == .phi)) {
                try json(w, .{ x.id(i), y.id(dst), .{ "cfg", stage } });
            } else {
                try json(w, .{ x.id(i), y.id(dst), .{same} });
            }
        }
        return;
    }
    if (y.scalar) |log| return log.emit(w, x, y, first);
    const unchanged = identical(&x.f, &y.f);
    for (0..@max(x.f.insts.len, y.f.insts.len)) |i| {
        const l = i < x.f.insts.len and x.f.insts.items(.op)[i] != .block;
        const r = i < y.f.insts.len and y.f.insts.items(.op)[i] != .block;
        if (!l and !r) continue;
        try comma(w, first);
        if (unchanged) {
            try json(w, .{ x.id(i), y.id(i), .{same} });
        } else {
            try json(w, .{ if (l) x.id(i) else null, if (r) y.id(i) else null, .{ unknown, y.pass } });
        }
    }
}

fn callsTo(f: *const F, callee: u32) bool {
    for (f.insts.items(.op), f.insts.items(.aux)) |op, target| if (op == .call and target == callee) return true;
    return false;
}

const Asked = struct { inlining: S, decisions: usize, changed: usize };

const Calls = struct {
    seen: std.AutoHashMapUnmanaged(u32, void) = .empty,
    a: A,
    w: *W,
    m: *const ssa.Module,
    symbols: []const S,

    fn add(c: *Calls, i: u32) !void {
        if ((try c.seen.getOrPut(c.a, i)).found_existing) return;
        if (c.seen.count() > 1) try c.w.writeByte(',');
        const f = &c.m.functions.items[i];
        try json(c.w, .{ .id = i, .function = c.symbols[i], .signature = f.signature() });
    }

    fn scan(c: *Calls, f: *const F) !void {
        for (f.insts.items(.op), f.insts.items(.aux)) |op, i| if (op == .call or op == .fn_ptr) try c.add(i);
        if (f.machine) |machine| for (machine.refs) |*ref| if (ref.target()) |p| try c.add(p.*);
    }
};

pub fn write(
    a: A,
    out: *W.Allocating,
    ex: *Explanation,
    m: *const ssa.Module,
    goal: S,
    target: S,
    image: anytype,
) !void {
    ex.functions_at = out.written().len;
    const w = &out.writer;
    for (m.functions.items, 0..) |*f, i| {
        const t = Trace.get(m, i) orelse continue;
        const states = t.states.items;
        const before = states[0];
        const after = Snapshot{ .base = -1, .f = f.*, .pass = "codegen" };
        try w.print("{{\"version\":2,\"id\":{d},\"function\":", .{i});
        try json(w, ex.symbols[i]);
        try w.print(",\"goal\":\"{s}\",\"target\":\"{s}\",\"params\":", .{ goal, target });
        try json(w, f.signature().params);
        try w.print(",\"result\":\"{t}\",\"convention\":\"{t}\",\"calls\":[", .{ f.ret_type, f.convention });
        var calls = Calls{ .a = a, .w = w, .m = m, .symbols = ex.symbols };
        defer calls.seen.deinit(a);
        for (states) |s| try calls.scan(&s.f);
        for (t.sites.items) |site| {
            try calls.scan(&site.body);
            if (m.traces.?[site.callee].original) |orig| try calls.scan(orig);
        }
        if (t.lowered) |body| try calls.scan(&body);
        try w.writeAll("],\"before\":");
        try graph(w, before);
        try w.writeAll(",\"after\":");
        try graph(w, after);
        try w.writeAll(",\"terms\":[");
        var first = true;
        for (states) |s| {
            if (s.scalar != null) {
                for (s.extra..s.f.insts.len) |j| {
                    try comma(w, &first);
                    try inst(w, s, j);
                }
            }
        }
        try w.writeAll("],\"stages\":[");
        for (states[1..], 0..) |s, j| {
            if (j != 0) try w.writeByte(',');
            try graph(w, s);
        }
        try w.writeAll("],\"inlines\":[");
        for (t.sites.items, 0..) |site, k| {
            if (k != 0) try w.writeByte(',');
            try w.print("{{\"stage\":{d},\"site\":{d},\"callee\":{d},\"range\":[{d},{d}],\"result\":{d},\"before\":", .{
                site.stage,
                site.site,
                site.callee,
                site.start,
                site.end,
                site.result,
            });
            if (m.traces.?[site.callee].original) |orig| {
                try graph(w, .{ .f = orig.*, .base = 0, .pass = "input" });
            } else {
                try w.writeAll("null");
            }
            try w.writeAll(",\"body\":");
            try graph(w, .{ .f = site.body, .base = 0, .pass = "inline" });
            try w.writeByte('}');
        }
        try w.writeAll("],\"asked\":");
        try json(
            w,
            if (f.attrs.inlining == .always or f.attrs.inlining == .never)
                @as(?Asked, .{
                    .inlining = @tagName(f.attrs.inlining),
                    .decisions = t.asked.decisions,
                    .changed = t.asked.changed,
                })
            else
                null,
        );
        try w.writeAll(",\"refused\":[");
        first = true;
        for (t.refused.keys(), t.refused.values()) |callee, no| {
            if (!callsTo(&after.f, callee)) continue;
            try comma(w, &first);
            try json(w, .{ .callee = callee, .why = no.why, .cost = no.cost, .limit = no.limit });
        }
        if (t.devirt.items.len != 0) {
            try w.writeAll("],\"devirt\":[");
            first = true;
            for (t.devirt.items) |ev| {
                try comma(w, &first);
                try json(w, .{
                    .site = ev.site,
                    .kind = @tagName(ev.kind),
                    .targets = ev.targets,
                    .reason = @tagName(ev.reason),
                });
            }
        }
        try w.writeAll("],\"leaves\":[");
        first = true;
        var leaves: std.AutoHashMapUnmanaged(u32, void) = .empty;
        defer leaves.deinit(a);
        for (states[1..], 0..) |s, k| {
            if (!mem.eql(u8, s.pass, "unwind")) continue;
            const input = &states[k].f;
            for (input.insts.items(.op), 0..) |op, j| {
                if (op != .unwind or s.f.insts.items(.op)[j] != .jump) continue;
                const callee = input.insts.items(.aux)[j - 1];
                const body = leaf(m, callee) orelse continue;
                if ((try leaves.getOrPut(a, callee)).found_existing) continue;
                try comma(w, &first);
                try w.print("[{d},", .{callee});
                try graph(w, .{ .base = 0, .f = body.*, .pass = "input" });
                try w.writeByte(']');
            }
        }
        try w.writeAll("],\"equal\":[");
        first = true;
        var prev = before;
        for (states[1..], 1..) |s, k| {
            try transition(w, prev, s, &first, t.sites.items, k, m);
            prev = s;
        }
        try transition(w, prev, after, &first, &.{}, 0, m);
        try w.writeAll("],\"roots\":{\"before\":");
        try roots(w, before);
        try w.writeAll(",\"after\":");
        try roots(w, after);
        try w.writeAll(",\"maps\":[");
        for (states[1..], 0..) |s, k| {
            if (k > 0) try w.writeByte(',');
            try json(w, .{
                .pass = s.pass,
                .blocks = s.blocks,
                .values = s.remap,
                .extra = s.f.insts.len - (if (s.scalar != null) s.extra else s.f.insts.len),
            });
        }
        try w.writeAll("]}");
        if (t.lowered) |body| {
            try w.writeAll(",\"lowering\":[\"unknown\",\"selection\"],\"lowered\":");
            try graph(w, .{ .base = -1, .f = body, .pass = "selection" });
        }
        if (t.machine.len != 0) try w.writeAll(t.machine) else {
            try w.writeAll(",\"homes\":null,\"relocations\":");
            if (f.machine) |body| try json(w, body.refs) else try w.writeAll("[]");
        }
        const offset = image.fn_byte_offsets.items[i];
        try w.print(",\"offset\":{d},\"frame\":{d},\"words\":[", .{ offset, image.fn_frame_sizes.items[i] });
        const units = if (@hasField(@TypeOf(image), "words"))
            image.words.items[offset / 4 ..][0..if (f.machine) |body| body.code.len / 4 else t.length]
        else
            image.bytes.items[offset..][0..image.fn_byte_lens.items[i]];
        for (units, 0..) |word, k| {
            if (k > 0) try w.writeByte(',');
            try json(w, word);
        }
        try w.writeAll("]}\n");
    }
    ex.bytes = out.written();
}
