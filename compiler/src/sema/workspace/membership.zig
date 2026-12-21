//! Resolve Cargo's package universe once, separately from the set selected at
//! the root. All paths are relative to the manifest and owned by graph.tmp.
const std = @import("std");
const manifest = @import("../../front/manifest.zig");
const CargoGraph = @import("graph.zig").CargoGraph;
const read = @import("packages.zig").read;
const excluded = @import("discovery.zig").excluded;
const Bytes = []const u8;
const Paths = std.ArrayList(Bytes);

pub const Member = struct {
    rel: Bytes,
    data: manifest.Manifest,
    selected: bool,
};

pub const Set = struct {
    entries: std.ArrayList(Member) = .empty,
    indices: std.StringHashMapUnmanaged(usize) = .empty,

    fn add(self: *Set, a: std.mem.Allocator, rel: Bytes) !void {
        const slot = try self.indices.getOrPut(a, rel);
        if (slot.found_existing) return;
        slot.value_ptr.* = self.entries.items.len;
        try self.entries.append(a, .{ .rel = rel, .data = undefined, .selected = false });
    }

    // A nested member owns its entire subtree, even when a parent is selected.
    pub fn includes(self: Set, path: Bytes) bool {
        var dir = path;
        while (std.fs.path.dirname(dir)) |parent| {
            if (self.indices.get(parent)) |i| return self.entries.items[i].selected;
            dir = parent;
        }
        return if (self.indices.get(".")) |i| self.entries.items[i].selected else false;
    }
};

pub fn collect(graph: *CargoGraph, base: Bytes, root: manifest.Manifest) !Set {
    const a = graph.tmp;
    var set: Set = .{};
    const virtual = root.has_workspace and root.package.name.len == 0;
    if (!virtual) try set.add(a, ".");
    for (root.workspace_members.items) |pattern| {
        for (try expand(graph, base, pattern)) |rel| {
            if (!excluded(&root, rel)) try set.add(a, rel);
        }
    }
    // Traverse local dependencies to a fixed point, including cycles.
    var i: usize = 0;
    while (i < set.entries.items.len) : (i += 1) {
        const rel = set.entries.items[i].rel;
        const is_root = std.mem.eql(u8, rel, ".");
        const m = if (is_root) root else try read(graph, try std.fs.path.join(a, &.{ base, rel })) orelse return error.MissingMemberManifest;
        if (root.has_workspace and m.package.name.len == 0) return error.MissingMemberPackage;
        set.entries.items[i].data = m;
        set.entries.items[i].selected = root.workspace_defaults == null and (virtual or is_root);
        if (!root.has_workspace) continue;
        for ([_][]const manifest.Dependency{ m.dependencies.items, m.dev_dependencies.items, m.build_dependencies.items }) |deps| {
            for (deps) |dep| {
                const inherited = if (dep.workspace) root.findWorkspaceDependency(dep.name) else null;
                const path = (if (inherited) |d| d.path else dep.path) orelse continue;
                const resolved = try @import("discovery.zig").resolvePath(a, &.{ if (dep.workspace) "." else rel, path });
                const child = if (std.fs.path.isAbsolute(resolved)) blk: {
                    const abs = try std.Io.Dir.cwd().realPathFileAlloc(graph.io, base, a);
                    break :blk @import("discovery.zig").logicalPath(try std.fs.path.relativeAlloc(a, abs, null, abs, resolved));
                } else resolved;
                if (std.fs.path.isAbsolute(child) or std.mem.eql(u8, child, "..") or std.mem.startsWith(u8, child, "../") or excluded(&root, child)) continue;
                try set.add(a, if (child.len == 0) "." else child);
            }
        }
    }
    if (root.workspace_defaults) |defaults| {
        for (defaults.items) |pattern| {
            for (try expand(graph, base, pattern)) |rel| {
                const idx = set.indices.get(rel) orelse return error.DefaultNotWorkspaceMember;
                set.entries.items[idx].selected = true;
            }
        }
    }
    return set;
}

fn less(_: void, a: Bytes, b: Bytes) bool {
    return std.mem.lessThan(u8, a, b);
}

// Expand one path component at a time. A recursive wildcard uses a worklist
// rather than following links recursively or retaining one fd per level.
fn expand(graph: *CargoGraph, base: Bytes, pattern: Bytes) ![]const Bytes {
    const a = graph.tmp;
    const path = try @import("discovery.zig").resolvePath(a, &.{pattern});
    if (std.fs.path.isAbsolute(path) or std.mem.eql(u8, path, "..") or std.mem.startsWith(u8, path, "../")) return error.MemberOutsideWorkspace;
    var paths: Paths = .empty;
    try paths.append(a, ".");
    var parts = std.mem.tokenizeAny(u8, path, "/\\");
    var glob = false;
    while (parts.next()) |part| {
        var next: Paths = .empty;
        const recursive = std.mem.eql(u8, part, "**");
        const wildcard = std.mem.findAny(u8, part, "*?[") != null;
        if (!recursive and std.mem.find(u8, part, "**") != null) return error.InvalidMemberPattern;
        glob = glob or wildcard;
        var index: usize = 0;
        while (index < paths.items.len) : (index += 1) {
            const parent = paths.items[index];
            if (!wildcard) {
                const child = try @import("discovery.zig").resolvePath(a, &.{ parent, part });
                if (!glob or try @import("discovery.zig").pathExists(graph.io, try std.fs.path.join(a, &.{ base, child }))) try next.append(a, child);
                continue;
            }
            if (recursive) try next.append(a, parent);
            var dir = try std.Io.Dir.cwd().openDir(graph.io, try std.fs.path.join(a, &.{ base, parent }), .{ .iterate = true });
            defer dir.close(graph.io);
            var it = dir.iterate();
            while (try it.next(graph.io)) |entry| {
                if (entry.kind != .directory and (recursive or entry.kind != .sym_link)) continue;
                if (!recursive and !try matches(part, entry.name)) continue;
                const child = try @import("discovery.zig").resolvePath(a, &.{ parent, entry.name });
                if (recursive) try paths.append(a, child) else try next.append(a, child);
            }
        }
        paths = next;
    }
    if (paths.items.len == 0) return error.UnmatchedMemberPattern;
    std.mem.sortUnstable(Bytes, paths.items, {}, less);
    return paths.items;
}

fn takeCodepoint(bytes: Bytes, offset: *usize) !u21 {
    const width = try std.unicode.utf8ByteSequenceLength(bytes[offset.*]);
    if (width > bytes.len - offset.*) return error.InvalidUtf8;
    const codepoint = try std.unicode.utf8Decode(bytes[offset.*..][0..width]);
    offset.* += width;
    return codepoint;
}

// The latest star is the only backtracking point needed within a component.
fn matches(pattern: Bytes, name: Bytes) !bool {
    var p: usize = 0;
    var n: usize = 0;
    var star: ?usize = null;
    var retry: usize = 0;
    while (n < name.len) {
        if (p < pattern.len) {
            const ch = try takeCodepoint(pattern, &p);
            if (ch == '*') {
                star = p;
                retry = n;
                continue;
            }
            var after = n;
            const current = try takeCodepoint(name, &after);
            var hit = ch == '?' or ch == current;
            if (ch == '[') {
                const end = std.mem.findScalarPos(u8, pattern, p, ']') orelse return error.InvalidMemberPattern;
                const negated = p < end and pattern[p] == '!';
                if (negated) p += 1;
                if (p == end) return error.InvalidMemberPattern;
                hit = false;
                while (p < end) {
                    const lo = try takeCodepoint(pattern, &p);
                    const hi = if (p + 1 < end and pattern[p] == '-') blk: {
                        p += 1;
                        break :blk try takeCodepoint(pattern, &p);
                    } else lo;
                    hit = hit or (lo <= current and current <= hi);
                }
                p += 1;
                hit = hit != negated;
            }
            if (hit) {
                n = after;
                continue;
            }
        }
        p = star orelse return false;
        _ = try takeCodepoint(name, &retry);
        n = retry;
    }
    return std.mem.trim(u8, pattern[p..], "*").len == 0;
}
