//! Whether locals that a walk is moved through can share one place.
const std = @import("std");
const g = @import("../flow/graph.zig");
const flow = @import("../flow/visit.zig");
const Site = flow.Site;
const Reach = flow.Reach;
const A = std.mem.Allocator;
const List = std.ArrayList;
const assert = std.debug.assert;
const Set = std.DynamicBitSetUnmanaged;

/// What each local was taken out of: a value of which it is a field, a walk of whose frame it is a part, or an iterator
/// whose place it took as the walk that its type runs.
///
/// Nothing names the local of such a value any more, so the end of its storage is free to say something else: the value
/// ends here. That is needed where an end does nothing and is left out. What was taken out of the value and has an end
/// that does something is still held, and the drops of all that follow at once. The program does not change by this,
/// and whoever copies a block copies it. `Host.unmark` takes it away before the graph is given back.
pub const Origins = struct {
    of: std.AutoHashMapUnmanaged(g.Local, List(g.Local)) = .empty,

    /// Each of `parts` was taken out of `whole`. A part can come out of several: a walk that is moved is in one local
    /// after the other, and has one frame. Where one of these ends, no other has a walk: see `apart`.
    pub fn add(o: *Origins, a: A, parts: []const g.Local, whole: g.Local) !void {
        for (parts) |part| {
            assert(part != whole);
            const slot = try o.of.getOrPutValue(a, part, .empty);
            try slot.value_ptr.append(a, whole);
        }
    }

    /// All that `parts` were taken out of, and what that was taken out of, and so on.
    pub fn above(o: *const Origins, a: A, parts: Set) !Set {
        var all: Set = try .initEmpty(a, parts.capacity());
        var work: List(g.Local) = .empty;
        var it = parts.iterator(.{});
        while (it.next()) |l| try work.append(a, @fromBackingInt(@intCast(l)));
        while (work.pop()) |part| {
            const wholes = o.of.get(part) orelse continue;
            for (wholes.items) |whole| {
                if (all.isSet(@backingInt(whole))) continue;
                all.set(@backingInt(whole));
                try work.append(a, whole);
            }
        }
        return all;
    }
};

/// Whether at no time two of `members` hold a walk. From where one gets its walk until it gives it away or the walk is
/// over, control must not come to another. That nothing names the walk any more is not enough, as it can have given
/// away a pointer to what it captured.
pub fn apart(a: A, b: *const g.Body, origins: *const Origins, members: Set) !bool {
    var it = members.iterator(.{});
    while (it.next()) |l| {
        var own: Set = try .initEmpty(a, members.capacity());
        own.set(l);
        var others = try members.clone(a);
        others.unset(l);
        const one: One = .{
            .l = @fromBackingInt(@intCast(l)),
            .others = others,
            .from = try origins.above(a, own),
            .others_from = try origins.above(a, others),
        };
        for (b.blocks, 0..) |block, i| {
            for (b.statementsOf(block), 0..) |st, n| {
                if (st != .assign or st.assign.place.path.len != 0 or st.assign.place.local != one.l) continue;
                if (!try one.alone(a, b, .{ .block = @intCast(i), .statement = @intCast(n + 1) })) return false;
            }
        }
    }
    return true;
}

const One = struct {
    l: g.Local,
    others: Set,
    /// What `l` was taken out of, and what the others were.
    from: Set,
    others_from: Set,

    /// Whether control comes to none of the others from `start` on, where `l` gets its walk, while `l` has it.
    fn alone(x: *const One, a: A, b: *const g.Body, start: Site) !bool {
        var work: Reach = try .of(a, b.blocks.len);
        var at: ?Site = start;
        while (at) |site| : (at = if (work.next()) |to| .{ .block = @backingInt(to), .statement = 0 } else null) {
            const block = b.blocks[site.block];
            const gone = for (b.statementsOf(block)[site.statement..]) |st| {
                if (flow.moved(st)) |m| if (m.from == x.l) break true;
                if (st == .storage_live) continue;
                if (st == .storage_dead) {
                    // What `l` was taken out of ends. Only drops of `l` and of its other parts follow. If one of the
                    // others is such a part, both had a walk at once, and `apart` finds that from where the first of
                    // them got its walk.
                    if (x.from.isSet(@backingInt(st.storage_dead))) break true;
                    // Another one ends. If all of them share a place, this says that what is in the place is over.
                    if (x.others_from.isSet(@backingInt(st.storage_dead))) return false;
                    continue;
                }
                if (try flow.involves(b, st, &x.others)) return false;
            } else false;
            if (gone) continue;
            if (block.terminator == .drop and block.terminator.drop.place.local == x.l) continue;
            if (try flow.involves(b, block.terminator, &x.others)) return false;
            try flow.successors(b.targets, block.terminator, &work, Reach.each);
        }
        return true;
    }
};
