//! Whether what ends a value does anything.
//!
//! By its type each walk has to be ended, as only its state says what it holds. If it can hold nothing whose end does
//! anything, neither does its own, nor that of whatever holds nothing but such walks. Most chains of iterators own
//! nothing, and without this each of their links would be ended at every exit of the loop.
const std = @import("std");
const g = @import("../flow/graph.zig");
const ty = @import("../types/ty.zig");
const graft = @import("graft.zig");
const instance = @import("instance.zig");
const Queue = @import("mod.zig").Queue;
const A = std.mem.Allocator;
const T = ty.Ty;

pub const Ends = struct {
    queue: *Queue,
    a: A,
    /// That of the instance whose values end.
    depth: u32,
    /// Whether the end of a value of this type does anything.
    found: std.AutoHashMapUnmanaged(T, bool) = .empty,

    /// How deep walks may stand in each other. The longest chain that the compiler takes has about 60 links. Of a
    /// deeper type the end counts as one that does something: it is copied to each exit of the loop as if the walk
    /// owned something.
    const levels_max = 128;

    /// What has to be called where a value of `t` ends. Null if its end does nothing.
    pub fn of(e: *Ends, t: T) !?T {
        const key = switch (try e.queue.ending(t, .whole)) {
            .trivial => return null,
            .item => |key| key,
        };
        const works = e.found.get(t) orelse works: {
            const works = e.acts(t, 0) catch |err| switch (err) {
                error.DropOverflow => true,
                else => return err,
            };
            // From inside of another type `t` would be too deep as well, so this answers for both.
            try e.found.put(e.a, t, works);
            break :works works;
        };
        return if (works) key else null;
    }

    /// Demands `key`, which ends a value of `t`. One of a walk that is put in place too is not needed: see
    /// `instance.zig`.
    pub fn demand(e: *Ends, t: T, key: T) !void {
        if (e.queue.ts.tag(t) != .coroutine) try e.queue.demand(key, e.depth + 1);
    }

    /// How many of `parts` have an end that does something.
    pub fn count(e: *Ends, parts: []const T) !usize {
        var n: usize = 0;
        for (parts) |t| n += @intFromBool(try e.of(t) != null);
        return n;
    }

    fn acts(e: *Ends, t: T, level: usize) anyerror!bool {
        return e.queue.needsDrop(t, Coroutines{ .ends = e, .level = level });
    }

    /// How `select.zig` asks about a walk that it finds in a type.
    const Coroutines = struct {
        ends: *Ends,
        level: usize,

        pub fn owes(c: Coroutines, t: T) anyerror!bool {
            const e = c.ends;
            if (e.found.get(t)) |known| return known;
            if (c.level == levels_max) return error.DropOverflow;
            const answer = switch (try e.queue.ending(t, .whole)) {
                .trivial => false,
                .item => |key| try e.writesOutside(key, c.level + 1),
            };
            try e.found.put(e.a, t, answer);
            return answer;
        }
    };

    /// Whether `key`, which ends a walk, does more than to write into its frame.
    fn writesOutside(e: *Ends, key: T, level: usize) !bool {
        const q = e.queue;
        const b = try instance.open(q, key, e.depth + 1) orelse return true;
        for (b.blocks) |block| {
            for (b.statementsOf(block)) |st| switch (st) {
                .storage_live, .storage_dead => {},
                .assign => |x| if (!inFrame(&b, x.place)) return true,
                else => return true,
            };
            switch (block.terminator) {
                .goto, .switch_int, .return_, .unreachable_, .unwind_resume, .unwind_terminate => {},
                .drop => |x| if (x.shell or
                    x.with != null or
                    try e.acts(try g.placeType(q.ts, b.locals, b.projections, x.place), level)) return true,
                else => return true,
            }
        }
        return false;
    }
};

/// Whether `p` is a local of `b`, a function of a walk, or in the walk's frame.
fn inFrame(b: *const g.Body, p: g.Place) bool {
    for (b.projection(p), 0..) |step, i| {
        if (step == .deref and (i != 0 or p.local != graft.receiver)) return false;
    }
    return true;
}
