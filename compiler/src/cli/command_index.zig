//! Session startup never opens the project. Resolve names only on a call or query.
const std = @import("std");
const discover = @import("../rust/package/discover.zig");
const workspace = @import("../rust/package/workspace.zig");
const normalized = @import("../rust/package/units.zig").normalized;
const A = std.mem.Allocator;
const S = []const u8;
const Member = discover.Member;
const eq = @import("../fast/command.zig").eq;

pub fn members(a: A, io: std.Io) ![]const Member {
    const cwd = std.Io.Dir.cwd();
    const root = cwd.realPathFileAlloc(io, "packages", a) catch |e| {
        if (e == error.FileNotFound) return &.{};
        return e;
    };
    cwd.access(io, "Cargo.toml", .{}) catch |e| {
        if (e != error.FileNotFound) return e;
        var why: S = "";
        return discover.members(a, io, root, "", &why);
    };
    const ws = try workspace.readSelected(a, io, ".", .all);
    var out: std.ArrayList(Member) = .empty;
    for (ws.roots) |p| {
        if (!workspace.within(root, p.dir)) continue;
        const base = std.fs.path.basename(p.dir);
        const short = if (eq(base, p.name) or (p.name.len > base.len and p.name[p.name.len - base.len - 1] == '-' and std.mem.endsWith(u8, p.name, base))) base else p.name;
        var m: Member = .{ .short = short, .name = p.name, .dir = p.dir };
        var bins: usize = 0;
        var default_bin: ?S = null;
        for (p.targets) |t| switch (t.kind) {
            .lib => m.lib = t.path,
            .bin => {
                bins += 1;
                m.main = t.path;
                if (eq(t.name, p.name)) default_bin = t.path;
            },
            .proc_macro, .build, .@"test" => {},
        };
        if (bins > 1) m.main = default_bin;
        try out.append(a, m);
    }
    // A folder name shared by two areas is not a unique shorthand.
    var counts: std.StringHashMapUnmanaged(usize) = .empty;
    for (out.items) |m| {
        const slot = try counts.getOrPut(a, try normalized(a, m.short));
        if (!slot.found_existing) slot.value_ptr.* = 0;
        slot.value_ptr.* += 1;
    }
    for (out.items) |*m| if (counts.get(try normalized(a, m.short)).? > 1) {
        m.short = m.name;
    };
    return out.items;
}

pub fn find(a: A, all: []const Member, name: S) !?Member {
    for (all) |m| if (eq(try normalized(a, m.name), name)) return m;
    for (all) |m| if (eq(try normalized(a, m.short), name)) return m;
    return null;
}

test "a package has the same qualified name after an area move" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const all = [_]Member{.{ .name = "tools-ink-pen", .short = "ink-pen", .dir = "packages/draw/ink-pen" }};
    for ([_]S{ "ink_pen", "tools_ink_pen" }) |name| try std.testing.expectEqualStrings(all[0].dir, (try find(arena.allocator(), &all, name)).?.dir);
}
