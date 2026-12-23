//! Words that name an associated type: `T::Item`, and `Item` in `Iterator<Item = u8>`. Names leave them open, since the
//! bounds of the item around them say which trait has it. What cannot be found stays unresolved in the records.
const std = @import("std");
const ids = @import("../ids.zig");
const paths = @import("../items/paths.zig");
const Context = @import("../items/context.zig").Context;
const Place = @import("../names/defs.zig").Place;
const Uses = @import("uses.zig").Uses;
const Database = @import("../session.zig").Database;
const Def = ids.Def;

pub fn all(q: *Database.Worker, uses: *Uses) !void {
    const c = uses.o.c;
    for (0..uses.o.homes.len) |b| {
        const buffer: ids.Buffer = @fromBackingInt(@as(u32, @intCast(b)));
        const t = c.ast(buffer);
        for (0..t.len()) |i| {
            const p: Place = .{ .buffer = buffer, .node = @fromBackingInt(@as(u32, @intCast(i))) };
            switch (t.tag(p.node)) {
                .ty_path => {
                    const n = t.as(.ty_path, p.node).path;
                    if (t.tag(n) != .path) continue;
                    const at: Place = .{ .buffer = buffer, .node = n };
                    const r = c.path(at) orelse continue;
                    const segments = t.list(t.as(.path, n).segments);
                    if (r.unresolved == 0 or segments.len == 0) continue;
                    const owner = c.owners.get(at) orelse continue;
                    const token = @backingInt(t.token(segments[segments.len - 1]));
                    if (try last(q, owner, buffer, at)) |d| try say(uses, buffer, token, d);
                },
                .path => {
                    const r = c.path(p) orelse continue;
                    if (r.unresolved != 0 or r.res != .def) continue;
                    if (q.kind(r.res.def) != .trait) continue;
                    const segments = t.list(t.as(.path, p.node).segments);
                    if (segments.len == 0) continue;
                    const args = t.as(.segment, segments[segments.len - 1]).args;
                    if (args == .none or t.tag(args) != .angle_args) continue;
                    const owner = c.owners.get(p) orelse continue;
                    for (t.list(t.as(.angle_args, args).args)) |x| {
                        const token = switch (t.get(x)) {
                            inline .assoc_eq, .assoc_bound => |y| y.name,
                            else => continue,
                        };
                        if (try member(q, owner, r.res.def, c.symbol(p, token))) |d| try say(uses, buffer, @backingInt(token), d);
                    }
                },
                else => {},
            }
        }
    }
}

fn say(uses: *Uses, buffer: ids.Buffer, token: u32, d: Def) !void {
    try uses.target(buffer, token, d);
    try uses.word(buffer, token, d);
}

/// The item that the last word of a type's path names.
fn last(q: *Database.Worker, owner: Def, buffer: ids.Buffer, at: Place) !?Def {
    // Another buffer means that a macro of the body gave it. The body's own types say what it is.
    if (q.bufferOf(owner) != buffer) return null;
    // Lifetimes do not change which item it is, so all that are left out count as new.
    var c: Context = .{ .input = true };
    const t = paths.path(q, owner, &c, at.node) catch |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        else => return null,
    };
    return if (q.types.tag(t) == .alias) q.types.get(t).alias.def else null;
}

fn member(q: *Database.Worker, owner: Def, trait: Def, name: ids.Symbol) !?Def {
    const args = q.identity(trait) catch |err| return if (err == error.OutOfMemory) error.OutOfMemory else null;
    const found = paths.member(q, owner, .{ .def = trait, .args = args }, name) catch |err| return if (err == error.OutOfMemory) error.OutOfMemory else null;
    return found.def;
}
