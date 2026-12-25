//! Session startup never opens the project. Resolve names only on a call or query.
const std = @import("std");
const discover = @import("../rust/package/discover.zig");
const workspace = @import("../rust/package/workspace.zig");
const normalized = @import("../rust/package/units.zig").normalized;
const A = std.mem.Allocator;
const S = []const u8;
const Member = discover.Member;
const eq = @import("../fast/command.zig").eq;
const Io = std.Io;

pub fn members(a: A, io: Io) ![]const Member {
    const cwd = Io.Dir.cwd();
    const graph = @import("../rust/package/mod.zig");
    var cache: graph.Cache = .{ .a = a, .io = io, .index_dir = "", .src_dir = "", .until = null };
    if (try graph.locateProject(a, &cache, ".")) |location| {
        return (try graph.Project.open(a, &cache, location.root)).members;
    }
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
        const short = if (eq(base, p.name) or
            (p.name.len > base.len and p.name[p.name.len - base.len - 1] == '-' and std.mem.endsWith(u8, p.name, base)))
            base
        else
            p.name;
        const reserved = @import("../rust/package/project.zig").reserved(try normalized(a, short));
        var m: Member = .{ .short = if (reserved) p.name else short, .name = p.name, .dir = p.dir };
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
    for (out.items) |*m| {
        if (counts.get(try normalized(a, m.short)).? > 1) {
            m.short = m.name;
        }
    }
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
    for ([_]S{ "ink_pen", "tools_ink_pen" }) |name| {
        try std.testing.expectEqualStrings(all[0].dir, (try find(arena.allocator(), &all, name)).?.dir);
    }
}

const lexer = @import("../rust/syntax/lexer.zig");
const call = @import("call.zig");
pub const Plan = union(enum) {
    program: Member,
    direct: call.Target,
    dependencies: S,
    unknown: S,
};

fn near(a: A, all: []const Member, name: S) !S {
    var best: usize = 0;
    var words: std.ArrayList(S) = .empty;
    for (all) |m| {
        const word = try normalized(a, m.short);
        var i: usize = 0;
        while (i < @min(word.len, name.len) and word[i] == name[i]) i += 1;
        if (i == 0 or i < best) continue;
        if (i > best) words.clearRetainingCapacity();
        best = i;
        if (words.items.len < 5) try words.append(a, word);
    }
    if (words.items.len == 0) return "";
    return std.fmt.allocPrint(a, "Packages near '{s}': {s}\n", .{ name, try std.mem.join(a, ", ", words.items) });
}

/// Keep expression arguments in source, including nested calls and literals.
/// A standalone call with no data can use the reflected grant adapter.
pub fn plan(a: A, io: Io, text: S) !?Plan {
    if (text.len == 0) return null;
    if (std.mem.find(u8, text, "::") == null) {
        if (!std.ascii.isAlphabetic(text[0]) and text[0] != '_') return null;
        for (text) |ch| if (!std.ascii.isAlphanumeric(ch) and ch != '_') return null;
    }
    var lex = try lexer.lex(a, text);
    defer lex.deinit(a);
    const tags = lex.tokens.items(.tag);
    if (lex.invalid_count != 0) return null;
    if (tags.len == 2 and tags[0] == .ident) {
        const name = lex.slice(text, 0);
        const all = try members(a, io);
        const m = try find(a, all, name) orelse return .{ .unknown = try near(a, all, name) };
        if (m.main != null) return .{ .program = m };
        if (m.lib != null) return .{ .direct = .{ .package = m.dir, .function = "main" } };
        return null;
    }
    var index: ?[]const Member = null;
    var seen: std.StringHashMapUnmanaged(void) = .empty;
    var deps: Io.Writer.Allocating = .init(a);
    var hint: S = "";
    for (tags, 0..) |tag, i| {
        if (tag != .ident or tags[i + 1] != .colon_colon or (i != 0 and tags[i - 1] == .colon_colon)) continue;
        const name = lex.slice(text, @intCast(i));
        if ((try seen.getOrPut(a, name)).found_existing) continue;
        if (index == null) index = try members(a, io);
        const m = try find(a, index.?, name) orelse {
            if (i == 0) hint = try near(a, index.?, name);
            continue;
        };
        if (m.lib == null) continue;
        if (i == 0 and tags.len == 6 and tags[2] == .ident and tags[3] == .l_paren and tags[4] == .r_paren)
            return .{ .direct = .{ .package = m.dir, .function = lex.slice(text, 2) } };
        try call.dependency(a, &deps.writer, name, m.dir);
    }
    if (deps.written().len != 0) return .{ .dependencies = deps.written() };
    if (hint.len != 0) return .{ .unknown = hint };
    return null;
}
