//! The labels of the bodies of a crate, and which of them a jump names.
const std = @import("std");
const IdMap = @import("../map.zig").Map;
const ids = @import("../ids.zig");
const Place = @import("defs.zig").Place;
const collect = @import("collect.zig");
const Crate = @import("crate.zig").Crate;
const Walk = @import("late.zig").Walk;
const A = std.mem.Allocator;
const assert = std.debug.assert;

pub const Label = struct {
    name: ids.Symbol,
    context: ids.Context,
    place: Place,
    /// The index in `Labels.all` of the one around it.
    around: ?u32,
};

pub const Labels = struct {
    /// Those of the bodies read so far, each after the one around it.
    all: std.ArrayList(Label) = .empty,
    /// For each block with items inside a label, the index in `all` of the innermost one around it.
    blocks: IdMap(ids.Def, u32) = .empty,

    /// Its index.
    pub fn add(l: *Labels, a: A, new: Label) !u32 {
        const i = l.count();
        if (new.around) |outer| assert(outer < i);
        try l.all.append(a, new);
        return i;
    }

    pub fn count(l: *const Labels) u32 {
        return @intCast(l.all.items.len);
    }

    pub fn clone(l: *const Labels, a: A) !Labels {
        return .{ .all = .fromOwnedSlice(try a.dupe(Label, l.all.items)), .blocks = try l.blocks.clone(a) };
    }
};

/// The index of the innermost label around an item.
pub fn around(c: *const Crate, item: ids.Def) ?u32 {
    // Most crates have no item inside a label, and need not look for one around each definition.
    if (c.labels.blocks.count() == 0) return null;
    var at = item;
    while (at != c.table.root) : (at = c.column(at, .parent)) if (c.labels.blocks.get(at)) |i| return i;
    return null;
}

/// The index of the label that a jump here names, also where it cannot reach it. What a local macro wrote means what it
/// would where the macro stands. That has to be before the jump and in a block around it. For a macro that another one
/// wrote, that other has to stand so before it.
pub fn named(w: *const Walk, name: ids.Symbol, written: ids.Context) ?u32 {
    const c = w.c;
    var context = written;
    var last = w.here.innermost;
    // The innermost block with items around the place, and the place.
    var block = w.owner;
    var at = w.at;
    while (true) {
        while (last) |i| {
            const x = c.labels.all.items[i];
            if (x.name == name and x.context == context) return i;
            last = x.around;
        }
        const site = collect.localSite(c, context) orelse return null;
        const macro = c.row(site.def);
        while (block != macro.parent) {
            if (block == c.table.root) return null;
            at = c.column(block, .place);
            block = c.column(block, .parent);
        }
        if (!before(c, macro.place, at)) return null;
        at = macro.place;
        last = c.labels.blocks.get(block) orelse return null;
        // Each context is older than the one before, so this ends.
        assert(@backingInt(site.written) < @backingInt(context));
        context = site.written;
    }
}

/// Whether one place in a block stands before another, where each macro call is what it gave. `Crate.sites` cannot say
/// this: what the walk of a body expands is collected after all that its block declares.
fn before(c: *const Crate, x: Place, y: Place) bool {
    var a = x;
    var b = y;
    while (a.buffer != b.buffer) {
        const later = if (@backingInt(a.buffer) > @backingInt(b.buffer)) &a else &b;
        const call = c.sources()[@backingInt(later.buffer)].from.call;
        // Each buffer comes from an older one, so this ends.
        assert(@backingInt(call.buffer) < @backingInt(later.buffer));
        later.* = call;
    }
    const t = c.ast(a.buffer);
    return @backingInt(t.token(a.node)) < @backingInt(t.token(b.node));
}
