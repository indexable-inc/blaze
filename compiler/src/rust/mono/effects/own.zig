//! What a generic function does by itself, whatever its caller gives it. A written row limits only this. What a value
//! of a type parameter does is in the row of the instance, so it reaches the caller, where it counts for whoever chose
//! the value.
//!
//! Asked of the definition, with its parameters open: an instance cannot tell `f()` from a call of the function that `f`
//! is. A function whose type names no parameter has one row in the program, which `Program` finds. So only what is
//! generic on the way is read again, and only for a definition that some instance goes beyond.
const std = @import("std");
const row = @import("../../effect.zig");
const graph = @import("graph.zig");
const reach = @import("reach.zig");
const intrinsics = @import("../intrinsics.zig");
const Queue = @import("../mod.zig").Queue;
const Def = @import("../../ids.zig").Def;
const T = @import("../../types/ty.zig").Term;
const Map = @import("../../map.zig").Map;
const by_constant = @import("chosen.zig");
const ArrayList = std.ArrayList;

pub const Definitions = struct {
    queue: *Queue,
    effects: reach.Effects,
    /// The calls of the program, by vertex.
    starts: []const usize,
    edges: []const u32,
    /// The same with what each call chose.
    by_value: *const by_constant.Graph,
    roots: Map(Def, reach.Node) = .empty,
    /// Once `settle` ran.
    whole: View = .{},

    /// What each function does by itself and in all, by number in `effects`.
    const View = struct {
        starts: []const usize = &.{},
        edges: []const u32 = &.{},
        local: []row.Row = &.{},
        rows: []const row.Row = &.{},
    };

    pub fn init(
        queue: *Queue,
        starts: []const usize,
        edges: []const u32,
        by_value: *const by_constant.Graph,
    ) Definitions {
        return .{ .queue = queue, .starts = starts, .edges = edges, .by_value = by_value, .effects = .{
            .a = queue.scratch,
            .q = queue.q,
            .ts = queue.ts,
            .cache = &queue.solve_cache,
            .keep = null,
            .question = .contract,
            .target = queue.out.target,
            .program = .{ .context = queue, .by_value = by_value, .find = find },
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
        /// The functions of the program that an instance calls only because its caller gave them. Null where not all
        /// are known.
        vertices: ?[]const u32,
        /// What else runs, by number in `effects`.
        rest: []const u32,
    };

    pub fn givenTo(s: *Definitions, job: u32) !Given {
        const e = &s.effects;
        const d, const args = s.function(job);
        try s.add(d);
        const seen = try e.a.alloc(bool, e.owns.items.len);
        @memset(seen, false);
        var left: ArrayList(u32) = .empty;
        var out: ArrayList(u32) = .empty;
        var rest: ArrayList(u32) = .empty;
        var known = true;
        const root = @backingInt(s.roots.get(d).?);
        const absent = try s.absentIn(job);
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
            for (e.edges.items[e.starts.items[i]..e.starts.items[i + 1]], e.starts.items[i]..) |to, at| {
                if (seen[to] or absent.contains(@intCast(at))) continue;
                seen[to] = true;
                try left.append(e.a, to);
            }
        }
        return .{ .vertices = if (known) out.items else null, .rest = rest.items };
    }

    fn function(s: *const Definitions, job: u32) struct { Def, T } {
        const f = s.queue.ts.get(s.queue.jobs.items[job].key).fn_def;
        return .{ f.def, f.args };
    }

    /// The definitions of all that an instance leads to in the program.
    fn reached(s: *const Definitions, job: u32) !Map(Def, void) {
        const a = s.effects.a;
        var out: Map(Def, void) = .empty;
        const seen = try a.alloc(bool, s.starts.len - 1);
        @memset(seen, false);
        var left: ArrayList(u32) = .empty;
        seen[job] = true;
        try left.append(a, job);
        while (left.pop()) |v| {
            if (v < s.queue.jobs.items.len) try out.put(a, s.function(v)[0], {});
            for (s.edges[s.starts[v]..s.starts[v + 1]]) |to| {
                if (seen[to]) continue;
                seen[to] = true;
                try left.append(a, to);
            }
        }
        return out;
    }

    /// The edges to impls that do not run in an instance: it leads to none of that definition, or the program has
    /// another one there.
    fn absentIn(s: *Definitions, job: u32) !Map(u32, void) {
        const e = &s.effects;
        var out: Map(u32, void) = .empty;
        if (e.choices.items.len == 0) return out;
        const d, const args = s.function(job);
        const runs = try s.reached(job);
        for (e.choices.items) |choice| {
            for (e.edges.items[choice.first..choice.end], choice.first..) |to, at| {
                if (!runs.contains(e.ts.get(e.keys.items[to].?.term).fn_def.def)) try out.put(e.a, @intCast(at), {});
            }
        }
        const seen = try e.a.alloc(bool, e.owns.items.len);
        @memset(seen, false);
        var left: ArrayList(u32) = .empty;
        const root = @backingInt(s.roots.get(d).?);
        seen[root] = true;
        try left.append(e.a, root);
        while (left.pop()) |i| {
            const start = e.starts.items[i];
            const end = e.starts.items[i + 1];
            for (e.choices.items) |choice| {
                if (choice.first < start or choice.end > end) continue;
                var nothing: ArrayList(u32) = .empty;
                var found = false;
                for (e.edges.items[choice.first..choice.end], choice.first..) |to, at| {
                    switch (try s.placed(e.keys.items[to].?.term, args)) {
                        .nothing => try nothing.append(e.a, @intCast(at)),
                        .unknown => {},
                        .vertex => found = true,
                    }
                }
                if (found) for (nothing.items) |at| try out.put(e.a, at, {});
            }
            for (e.edges.items[start..end], start..) |to, at| {
                if (seen[to] or out.contains(@intCast(at))) continue;
                seen[to] = true;
                try left.append(e.a, to);
            }
        }
        return out;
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
            const given = try s.givenTo(@intCast(i));
            // Two functions that call each other can do so through what was given.
            var sum: row.Row = row.cycle;
            for (given.vertices orelse continue) |v| sum |= rows[v];
            for (given.rest) |n| sum |= s.whole.local[n];
            const left = rows[i] & ~sum;
            if (left == 0) continue;
            queue.out.at = f.def;
            queue.out.fault = try std.fmt.allocPrint(queue.a, "Nobody answers for {s} in {s}", .{
                row.word(@fromBackingInt(@intCast(@ctz(left)))),
                queue.q.text(queue.q.name(f.def)),
            });
            return error.EffectViolation;
        }
    }

    const Placed = union(enum) { nothing, unknown, vertex: u32 };

    fn placed(s: *Definitions, open_term: T, args: T) !Placed {
        const queue = s.queue;
        const key = queue.represent(open_term, args) catch |err|
            return if (err == error.OutOfMemory) error.OutOfMemory else .unknown;
        if (queue.ts.tag(key) != .fn_def) return .unknown;
        const f = queue.ts.get(key).fn_def;
        if (queue.q.langOf(f.def) == .drop_glue) {
            const parts = queue.ts.items(f.args);
            const end = queue.ending(parts[0].term(), if (parts.len == 2) .shell else .whole) catch |err|
                return if (err == error.OutOfMemory) error.OutOfMemory else .unknown;
            if (end == .trivial) return .nothing;
        }
        const vertex = numbered(queue, key) catch |err|
            return if (err == error.OutOfMemory) error.OutOfMemory else .unknown;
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
        s.whole = try s.view(rows, s.effects.starts.items, s.effects.edges.items);
    }

    fn view(s: *Definitions, rows: []const row.Row, starts: []const usize, edges: []const u32) !View {
        const e = &s.effects;
        const trusted = try e.a.alloc(row.Row, e.owns.items.len);
        const local = try e.a.alloc(row.Row, trusted.len);
        for (e.owns.items, local, trusted) |own, *to, *mask| {
            to.* = if (own.vertex) |v| rows[v] else own.whole();
            mask.* = own.trusted;
        }
        return .{
            .starts = starts,
            .edges = edges,
            .local = local,
            .rows = try graph.settleMasked(row.Row, e.a, starts, edges, local, row.cycle, trusted),
        };
    }

    /// The same for one instance, without the impls that others have.
    pub fn instance(s: *Definitions, job: u32, rows: []const row.Row) !View {
        const e = &s.effects;
        const absent = try s.absentIn(job);
        if (absent.count() == 0) return s.whole;
        const starts = try e.a.alloc(usize, e.starts.items.len);
        var edges: ArrayList(u32) = .empty;
        for (starts[0 .. starts.len - 1], 0..) |*start, i| {
            start.* = edges.items.len;
            for (e.edges.items[e.starts.items[i]..e.starts.items[i + 1]], e.starts.items[i]..) |to, at| {
                if (!absent.contains(@intCast(at))) try edges.append(e.a, to);
            }
        }
        starts[starts.len - 1] = edges.items.len;
        return s.view(rows, starts, edges.items);
    }

    pub fn of(s: *const Definitions, seen: View, d: Def) row.Row {
        return seen.rows[@backingInt(s.roots.get(d).?)];
    }

    /// Search through the boundary in one pass. The first concrete callee
    /// reached can itself have a longer path than another callee.
    pub fn witness(
        s: *const Definitions,
        seen: View,
        d: Def,
        mask: row.Row,
        calls: anytype,
        rows: []const row.Row,
    ) !struct { defs: []const Def, vertices: []const u32 } {
        const e = &s.effects;
        const offset: u32 = @intCast(seen.rows.len);
        const starts = try e.a.alloc(usize, seen.rows.len + calls.starts.len);
        @memcpy(starts[0..offset], seen.starts[0..offset]);
        for (starts[offset..], calls.starts) |*to, start| to.* = seen.edges.len + start;
        const edges = try e.a.alloc(u32, seen.edges.len + calls.edges.len);
        for (edges[0..seen.edges.len], seen.edges) |*to, target|
            to.* = if (e.owns.items[target].vertex) |v| offset + v else target;
        for (edges[seen.edges.len..], calls.edges) |*to, target| to.* = offset + target;
        const local = try std.mem.concat(e.a, row.Row, &.{ seen.local, calls.local });
        const all = try std.mem.concat(e.a, row.Row, &.{ seen.rows, rows });
        const path = try graph.witness(e.a, starts, edges, local, all, @backingInt(s.roots.get(d).?), mask);
        const boundary = for (path, 0..) |v, i| {
            if (v >= offset) break i;
        } else path.len;
        const vertices = try e.a.alloc(u32, path.len - boundary);
        for (vertices, path[boundary..]) |*to, v| to.* = v - offset;
        var defs: ArrayList(Def) = .empty;
        const q = s.queue.q;
        for (path[0..boundary]) |i| {
            const next: ?Def = if (e.keys.items[i]) |key| switch (e.ts.tag(key.term) == .fn_def) {
                true => e.ts.get(key.term).fn_def.def,
                false => null,
            } else null;
            // A method of a trait and what an impl has for it are one step.
            if (next != null and defs.items.len > 1) {
                const last = defs.items[defs.items.len - 1];
                const parent = q.parent(last);
                if (parent != null and q.kind(parent.?) == .trait and q.name(last) == q.name(next.?)) _ = defs.pop();
            }
            try defs.append(e.a, next.?);
        }
        // The impl can be the first concrete callee.
        if (vertices.len != 0 and defs.items.len > 1) {
            const last = defs.items[defs.items.len - 1];
            const parent = q.parent(last);
            if (parent != null and
                q.kind(parent.?) == .trait and
                std.mem.eql(u8, q.text(q.name(last)), calls.names[vertices[0]]))
            {
                _ = defs.pop();
            }
        }
        return .{ .defs = defs.items, .vertices = vertices };
    }
};
