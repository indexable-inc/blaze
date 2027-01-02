//! Takes a value apart that holds a walk, such as an adapter: each of its fields becomes a local of the loop. A walk in
//! one is then a whole local like any other, which `walk.zig` can put in place.
const std = @import("std");
const g = @import("../flow/graph.zig");
const ty = @import("../types/ty.zig");
const graft = @import("graft.zig");
const Walks = @import("walk.zig").Walks;
const flow = @import("../flow/visit.zig");
const endsOneOf = flow.endsOneOf;
const involves = flow.involves;
const moved = flow.moved;
const List = std.ArrayList;
const T = ty.Ty;
const Host = graft.Host;
const Set = std.DynamicBitSetUnmanaged;
const assert = std.debug.assert;

/// The types of the fields of `t`, if a value of `t` is nothing but its fields, all of which it always has.
fn fieldsOf(w: *Walks, t: T) !?[]const T {
    const q = w.queue;
    switch (w.ts.get(t)) {
        .tuple => |x| {
            const elems = w.ts.items(x.elems);
            const out = try w.a.alloc(T, elems.len);
            for (elems, out) |elem, *to| to.* = elem.term();
            return out;
        },
        .adt => |x| {
            const info = try q.q.adt(x.def);
            if (info.kind != .struct_ or info.flags.manually_drop or info.flags.owned_box) return null;
            // Whoever has the address of a field may rely on where the type puts it.
            const repr = info.repr;
            if (repr.pack != null or repr.alignment != null or repr.simd or repr.scalable) return null;
            // Its own destructor is given all of it.
            if (try q.implements(q.q.lang(.drop) orelse return null, t) orelse true) return null;
            const fields = info.variants[0].fields;
            const out = try w.a.alloc(T, fields.len);
            for (fields, out) |id, *to| to.* = try q.concrete(try q.q.typeOf(id), x.args);
            return out;
        },
        else => return null,
    }
}

/// Whether all that `node` touches of `set` are fields.
fn onlyFields(b: *const g.Body, node: anytype, set: *const Set) !bool {
    var fields: Fields = .{ .b = b, .set = set };
    try flow.visit(b, node, &fields);
    return fields.ok;
}

const Fields = struct {
    b: *const g.Body,
    set: *const Set,
    ok: bool = true,

    pub fn at(s: *@This(), p: g.Place, _: flow.How) !void {
        if (!s.set.isSet(@backingInt(p.local))) return;
        const steps = s.b.projection(p);
        if (steps.len == 0 or steps[0] != .field) s.ok = false;
    }
};

/// Takes `l` apart, and the locals that it is moved from and to.
///
/// This keeps the meaning. Nobody borrows such a value whole, so nobody can tell where its fields are. Its type has
/// no destructor of its own, and its fields end in the order of their declaration, as they did.
pub fn split(w: *Walks, l: g.Local) anyerror!bool {
    const h = &w.h;
    const fields = try fieldsOf(w, h.locals.items[@backingInt(l)].ty) orelse return false;
    const set = try w.movedThrough(l) orelse return false;
    const b = h.view();
    var maker: ?u32 = null;
    for (h.blocks.items, 0..) |block, i| {
        for (h.list(block.statements)) |st| {
            if (!try involves(&b, st, &set) or st == .storage_live or st == .storage_dead) continue;
            if (moved(st) != null) continue;
            if (st == .assign and
                st.assign.place.path.len == 0 and
                set.isSet(@backingInt(st.assign.place.local)))
            {
                // The type that holds this one is finite, so this ends.
                if (w.takenField(st)) |from| return if (set.isSet(@backingInt(from))) false else split(w, from);
                if (st.assign.value != .aggregate) return false;
                const made = st.assign.value.aggregate;
                if (made.kind != .tuple and (made.kind != .adt or made.kind.adt.active_field != null) or
                    made.fields.len != fields.len)
                {
                    return false;
                }
                if (try flow.readsOneOf(&b, st.assign.value, &set)) return false;
                continue;
            }
            if (!try onlyFields(&b, st, &set)) return false;
        }
        if (!try involves(&b, block.terminator, &set)) continue;
        switch (block.terminator) {
            .drop => |x| if (endsOneOf(block.terminator, &set)) {
                if (x.shell or x.with != null) return false;
                continue;
            },
            .call => |x| if (passes(w, x, &set)) {
                maker = @intCast(i);
                continue;
            },
            .tail_call => return false,
            else => {},
        }
        if (!try onlyFields(&b, block.terminator, &set)) return false;
    }
    if (maker) |x| return w.make(x);
    if (!w.reserve(w.endCount(&set) * try w.endingMax(fields))) return false;
    try divide(w, &set, fields);
    return true;
}

/// Whether all of one of `set` goes into the call or comes out of it.
fn passes(w: *const Walks, c: @FieldType(g.Terminator, "call"), set: *const Set) bool {
    if (c.dest.path.len == 0 and set.isSet(@backingInt(c.dest.local))) return true;
    return for (w.h.operands.items[c.args.start..][0..c.args.len]) |op| {
        if (op == .move and op.move.path.len == 0 and set.isSet(@backingInt(op.move.local))) break true;
    } else false;
}

/// The locals that stand for the fields of others.
const Parts = struct {
    h: *const Host,
    /// The first one of each local that is divided.
    first: []const ?u32,
    fields: usize,

    fn of(m: Parts, x: g.Local) ?u32 {
        return m.first[@backingInt(x)];
    }

    fn field(start: u32, k: usize) g.Local {
        return @fromBackingInt(start + @as(u32, @intCast(k)));
    }

    /// All that stand for one local.
    fn row(m: Parts, start: u32) ![]const g.Local {
        const out = try m.h.a.alloc(g.Local, m.fields);
        for (out, 0..) |*to, k| to.* = field(start, k);
        return out;
    }

    pub fn at(m: Parts, p: g.Place) !g.Place {
        const start = m.of(p.local) orelse return p;
        return .{
            .local = field(start, m.h.projections.items[p.path.start].field.index),
            .path = .{ .start = p.path.start + 1, .len = p.path.len - 1 },
        };
    }

    /// If `st` is about all of a divided local, appends the same for each of its fields and says true.
    fn spread(m: Parts, st: g.Statement, all: *List(g.Statement)) !bool {
        const whole = switch (st) {
            .storage_live, .storage_dead => |l| l,
            .assign => |x| if (x.place.path.len == 0) x.place.local else return false,
            else => return false,
        };
        const start = m.of(whole) orelse return false;
        for (0..m.fields) |k| {
            const one = field(start, k);
            try all.append(m.h.a, switch (st) {
                .storage_live => .{ .storage_live = one },
                .storage_dead => .{ .storage_dead = one },
                .assign => |x| .{ .assign = .{ .place = .of(one), .value = .{ .use = if (moved(st)) |move|
                    .{ .move = .of(field(m.of(move.from).?, k)) }
                else
                    m.h.operands.items[x.value.aggregate.fields.start + k] } } },
                else => unreachable,
            });
        }
        return true;
    }
};

/// Puts a local for each of `fields` in the place of each local of `set`.
fn divide(w: *Walks, set: *const Set, fields: []const T) !void {
    assert(fields.len != 0);
    const h = &w.h;
    const first = try w.a.alloc(?u32, h.locals.items.len);
    @memset(first, null);
    const parts: Parts = .{ .h = h, .first = first, .fields = fields.len };
    var it = set.iterator(.{});
    while (it.next()) |x| {
        const start = try graft.index(h.locals.items.len);
        first[x] = start;
        const origin = h.locals.items[x].origin;
        for (fields) |field| _ = try h.local(field, origin);
        try w.origins.add(w.a, try parts.row(start), @fromBackingInt(@intCast(x)));
    }
    var m: graft.Change(Parts) = .{ .h = h, .of = parts };
    var all: List(g.Statement) = .empty;
    const n = h.blocks.items.len;
    for (0..n) |i| {
        const block = h.blocks.items[i];
        if (!try flow.blockInvolves(&h.view(), block, set)) continue;
        all.clearRetainingCapacity();
        for (h.list(block.statements)) |st| {
            if (try parts.spread(st, &all)) continue;
            const made = try graft.mapStatement(&m, st);
            try all.append(w.a, made);
        }
        // The statements above may have moved the lists.
        const b = h.view();
        const terminator: g.Terminator = if (endsOneOf(block.terminator, set)) ended: {
            const x = block.terminator.drop;
            const row = try parts.row(parts.of(x.place.local).?);
            try h.over(&all, x.place.local);
            const entry = try h.endAll(row, block, x.target, x.unwind, &w.ends);
            break :ended .{ .goto = entry };
        } else if (try involves(&b, block.terminator, set))
            try graft.mapTerminator(&m, block.terminator)
        else
            block.terminator;
        const said = try h.say(all.items);
        h.blocks.items[i].statements = said;
        h.blocks.items[i].terminator = terminator;
    }
    it = set.iterator(.{});
    while (it.next()) |x| h.locals.items[x].ty = .unit;
}
