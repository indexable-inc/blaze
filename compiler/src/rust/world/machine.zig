//! Join optimizer decisions to the same definition names as the front end.
//! SSA has no source node for each instruction. The owner is the root.
const std = @import("std");
const Decision = @import("keep.zig").Decision;
const fact = @import("fact.zig");
const outline = @import("outline.zig");
const id = @import("id.zig");
const A = std.mem.Allocator;
const Def = @FieldType(outline.Definition, "def");
const S = []const u8;

pub const Sink = struct {
    a: A,
    o: *outline.Outline,
    owners: []const Def,
    arguments: []const ?u128,
    decisions: std.ArrayList(Decision) = .empty,
    last: ?usize = null,
    next: std.EnumArray(fact.Kind, u32) = .initFill(0),

    pub fn select(s: *Sink, name: ?S) ![]const bool {
        const selected = try s.a.alloc(bool, s.owners.len);
        for (s.owners, selected) |d, *yes| {
            yes.* = d != Def.none and !d.isMade() and d.owner() == s.o.c.options.id;
            if (yes.*) {
                if (name) |wanted| {
                    yes.* = std.mem.eql(u8, s.o.definitions[s.o.index(d)].id, wanted);
                }
            }
        }
        return selected;
    }

    fn append(s: *Sink, i: usize, value: fact.Value) !void {
        if (s.last != i) {
            s.next = .initFill(0);
            s.last = i;
        }
        const counter = s.next.getPtr(value);
        try s.decisions.append(s.a, .{
            .definition = s.o.definitions[s.o.index(s.owners[i])].id,
            .arguments = s.arguments[i],
            .ordinal = counter.*,
            .value = value,
        });
        counter.* += 1;
    }

    pub fn inlined(s: *Sink, i: usize, callee: u32) !void {
        if (callee >= s.owners.len) return;
        const d = s.owners[callee];
        if (d == Def.none or d.isMade()) return;
        try s.append(i, .{ .inlined = .{ .callee = try s.o.names.get(id.itemOf(s.o.c, d)) } });
    }

    pub fn width(s: *Sink, i: usize, lanes: u32) !void {
        std.debug.assert(lanes != 0);
        try s.append(i, .{ .vector_width = lanes });
    }
};

fn digest(bytes: S) [16]u8 {
    var hash = std.crypto.hash.Blake3.init(.{});
    hash.update(bytes);
    var out: [16]u8 = undefined;
    hash.final(&out);
    return out;
}

pub fn join(
    a: A,
    before: []const fact.Row,
    more: []const Decision,
    r: fact.Request,
    machine: S,
    options: S,
) ![]const fact.Row {
    const cpu = digest(machine);
    const goal = digest(options);
    var rows: std.ArrayList(fact.Row) = try .initCapacity(a, before.len + more.len);
    rows.appendSliceAssumeCapacity(before);
    for (more) |x| {
        if (!r.wants(x.value)) continue;
        var args: [16]u8 = undefined;
        if (x.arguments) |v| std.mem.writeInt(u128, &args, v, .little);
        rows.appendAssumeCapacity(.{
            .definition = x.definition,
            .place = .{},
            .ordinal = x.ordinal,
            .value = x.value,
            .context = .{ .machine = cpu, .options = goal, .arguments = if (x.arguments != null) args else null },
        });
    }
    return rows.items;
}
