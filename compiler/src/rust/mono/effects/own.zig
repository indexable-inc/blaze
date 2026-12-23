//! What a generic function does by itself, whatever its caller gives it. A written row limits only this. What a value of a
//! type parameter does is in the row of the instance, so it reaches the caller, where it counts for whoever chose the value.
//!
//! Asked of the definition, with its parameters open: an instance cannot tell `f()` from a call of the function that `f` is.
//! A function whose type names no parameter has one row in the program, which `Program` finds. So only what is generic on
//! the way is read again, and only for a definition that some instance goes beyond.
const std = @import("std");
const row = @import("../../effect.zig");
const graph = @import("graph.zig");
const reach = @import("reach.zig");
const intrinsics = @import("../intrinsics.zig");
const Queue = @import("../mod.zig").Queue;
const Def = @import("../../ids.zig").Def;
const T = @import("../../types/ty.zig").Term;
const Map = @import("../../map.zig").Map;

pub const Definitions = struct {
    queue: *Queue,
    effects: reach.Effects,
    roots: Map(Def, reach.Node) = .empty,
    /// By number in `effects`, once `settle` ran.
    local: []row.Row = &.{},
    rows: []const row.Row = &.{},

    pub fn init(queue: *Queue) Definitions {
        return .{ .queue = queue, .effects = .{
            .a = queue.scratch,
            .q = queue.q,
            .ts = queue.ts,
            .cache = &queue.solve_cache,
            .keep = null,
            .question = .contract,
            .program = .{ .context = queue, .find = find },
        } };
    }

    /// Whether a caller chooses a type of `d`.
    pub fn open(s: *const Definitions, d: Def) !bool {
        const kind = s.queue.q.kind(d);
        if (kind != .fn_ and kind != .assoc_fn) return false;
        for (s.queue.ts.items(try s.queue.q.identity(d))) |arg| if (arg.sort == .ty) return true;
        return false;
    }

    /// Follows `d` and all that it calls.
    pub fn add(s: *Definitions, d: Def) !void {
        const slot = try s.roots.getOrPut(s.effects.a, d);
        if (slot.found_existing) return;
        slot.value_ptr.* = try s.effects.definition(d);
        try s.effects.follow(s.queue.q.query_scratch orelse s.queue.a);
    }

    const Given = struct {
        /// The functions of the program that an instance calls only because its caller gave them. Null where not all are known.
        vertices: ?[]const u32,
        /// What else runs, by number in `effects`.
        rest: []const u32,
    };
    pub fn givenTo(s: *Definitions, d: Def, args: T) !Given {
        const e = &s.effects;
        try s.add(d);
        const seen = try e.a.alloc(bool, e.owns.items.len);
        @memset(seen, false);
        var left: std.ArrayList(u32) = .empty;
        var out: std.ArrayList(u32) = .empty;
        var rest: std.ArrayList(u32) = .empty;
        var known = true;
        const root = @backingInt(s.roots.get(d).?);
        seen[root] = true;
        try left.append(e.a, root);
        while (left.pop()) |i| {
            const own = e.owns.items[i];
            if (own.given) switch (try s.placed(e.keys.items[i].?.term, args)) {
                // Its vertex has all that it calls.
                .nothing => continue,
                .unknown => known = false,
                .vertex => |v| {
                    try out.append(e.a, v);
                    continue;
                },
            };
            try rest.append(e.a, i);
            if (own.lost) known = false;
            for (e.special.items) |call| if (call[0] == i and !seen[call[1]]) {
                seen[call[1]] = true;
                try left.append(e.a, call[1]);
            };
            for (e.edges.items[e.starts.items[i]..e.starts.items[i + 1]]) |to| {
                if (seen[to]) continue;
                seen[to] = true;
                try left.append(e.a, to);
            }
        }
        return .{ .vertices = if (known) out.items else null, .rest = rest.items };
    }

    /// Whether each effect of every generic instance is one of its definition or of what its caller gave. For tests.
    pub fn audit(s: *Definitions, rows: []const row.Row, trusted: []const row.Row) !void {
        const queue = s.queue;
        const made = queue.jobs.items;
        for (made) |job| {
            const f = queue.ts.get(job.key).fn_def;
            if (job.made == .source and queue.q.langOf(f.def) != .drop_glue and try s.open(f.def)) try s.add(f.def);
        }
        if (s.roots.count() == 0) return;
        try s.settle(rows);
        for (made, 0..) |job, i| {
            const f = queue.ts.get(job.key).fn_def;
            if (trusted[i] != 0 or !s.roots.contains(f.def)) continue;
            const given = try s.givenTo(f.def, f.args);
            // Two functions that call each other can do so through what was given.
            var sum: row.Row = row.cycle;
            for (given.vertices orelse continue) |v| sum |= rows[v];
            for (given.rest) |n| sum |= s.local[n];
            const left = rows[i] & ~sum;
            if (left == 0) continue;
            queue.out.at = f.def;
            queue.out.fault = try std.fmt.allocPrint(queue.a, "Nobody answers for {s} in {s}", .{ row.word(@fromBackingInt(@intCast(@ctz(left)))), queue.q.text(queue.q.name(f.def)) });
            return error.EffectViolation;
        }
    }

    const Placed = union(enum) { nothing, unknown, vertex: u32 };
    fn placed(s: *Definitions, open_term: T, args: T) !Placed {
        const queue = s.queue;
        const key = queue.represent(open_term, args) catch |err| return if (err == error.OutOfMemory) error.OutOfMemory else .unknown;
        if (queue.ts.tag(key) != .fn_def) return .unknown;
        const f = queue.ts.get(key).fn_def;
        if (queue.q.langOf(f.def) == .drop_glue) {
            const parts = queue.ts.items(f.args);
            const end = queue.ending(parts[0].term(), if (parts.len == 2) .shell else .whole) catch |err| return if (err == error.OutOfMemory) error.OutOfMemory else .unknown;
            if (end == .trivial) return .nothing;
        }
        const vertex = numbered(queue, key) catch |err| return if (err == error.OutOfMemory) error.OutOfMemory else .unknown;
        if (vertex) |v| return .{ .vertex = v };
        const parts = queue.ts.items(f.args);
        if (parts.len != 0 and parts[0].sort == .ty) {
            const self = queue.ts.tag(parts[0].term());
            if (self == .fn_ptr or self == .dynamic) return .unknown;
        }
        // No code calls it by name. What the compiler puts in place of a call has its effects in the caller's own.
        return if (intrinsics.find(queue.q, f.def) catch return .unknown) |_| .unknown else .nothing;
    }

    /// The vertex of a closed function type in the graph of the program: a job, or a foreign function after all jobs.
    fn find(context: *anyopaque, t: T) error{OutOfMemory}!?u32 {
        const queue: *Queue = @ptrCast(@alignCast(context));
        // A name that means nothing here is no fault of the program.
        const fault = queue.out.fault;
        const step = queue.out.step;
        defer {
            queue.out.fault = fault;
            queue.out.step = step;
        }
        return numbered(queue, t) catch |err| if (err == error.OutOfMemory) error.OutOfMemory else null;
    }

    fn numbered(queue: *Queue, t: T) !?u32 {
        const key = try queue.represent(t, T.no_args);
        const known = queue.ids.get(key) orelse known: {
            const args = queue.ts.items(queue.ts.get(key).fn_def.args);
            // Asking would add to the tables of the program.
            if (args.len != 0 and args[0].sort == .ty and queue.ts.tag(args[0].term()) == .dynamic) return null;
            break :known queue.ids.get(try queue.dispatch.resolve(queue, key)) orelse return null;
        };
        return if (known.symbol() != null) @intCast(queue.jobs.items.len + known.id) else known.id;
    }

    /// `rows` are those of the program, by vertex.
    pub fn settle(s: *Definitions, rows: []const row.Row) !void {
        const e = &s.effects;
        const trusted = try e.a.alloc(row.Row, e.owns.items.len);
        s.local = try e.a.alloc(row.Row, trusted.len);
        for (e.owns.items, s.local, trusted) |own, *to, *mask| {
            to.* = if (own.vertex) |v| rows[v] else own.whole();
            mask.* = own.trusted;
        }
        s.rows = try graph.settleMasked(row.Row, e.a, e.starts.items, e.edges.items, s.local, row.cycle, trusted);
    }

    pub fn of(s: *const Definitions, d: Def) row.Row {
        return s.rows[@backingInt(s.roots.get(d).?)];
    }

    /// A way from `d` to what has the effect `mask`: definitions, then maybe a vertex of the program that has it or leads on.
    pub fn witness(s: *const Definitions, d: Def, mask: row.Row) !struct { defs: []const Def, vertex: ?u32 } {
        const e = &s.effects;
        const path = try graph.witness(e.a, e.starts.items, e.edges.items, s.local, s.rows, @backingInt(s.roots.get(d).?), mask);
        const vertex = e.owns.items[path[path.len - 1]].vertex;
        var defs: std.ArrayList(Def) = .empty;
        const q = s.queue.q;
        for (path[0 .. path.len - @intFromBool(vertex != null)]) |i| {
            const next = e.ts.get(e.keys.items[i].?.term).fn_def.def;
            // A method of a trait and what an impl has for it are one step.
            if (defs.items.len > 1) {
                const last = &defs.items[defs.items.len - 1];
                const parent = q.parent(last.*);
                if (parent != null and q.kind(parent.?) == .trait and q.name(last.*) == q.name(next)) {
                    last.* = next;
                    continue;
                }
            }
            try defs.append(e.a, next);
        }
        return .{ .defs = defs.items, .vertex = vertex };
    }
};
