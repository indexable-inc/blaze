//! Inventory the project once. Only a reached member needs its source read.
const std = @import("std");
const below = @import("../paths.zig").below;
const modules = @import("../names/modules.zig");
const lexer = @import("../syntax/lexer.zig");
const A = std.mem.Allocator;
const Io = std.Io;
const S = []const u8;
const path = std.fs.path;

pub const Member = struct {
    name: S,
    dir: S,
    lib: ?S = null,
    main: ?S = null,
};

fn eq(x: S, y: S) bool {
    return std.mem.eql(u8, x, y);
}

fn less(_: void, x: S, y: S) bool {
    return std.mem.lessThan(u8, x, y);
}

/// A src/ entry belongs to the parent. Still walk below src/ for other packages.
pub fn members(a: A, io: Io, root: S, why: *S) ![]const Member {
    var dirs: std.ArrayList(S) = .empty;
    try dirs.append(a, root);
    var found: std.StringArrayHashMapUnmanaged(Member) = .empty;
    var index: usize = 0;
    while (index < dirs.items.len) : (index += 1) {
        const base = dirs.items[index];
        const dir = try Io.Dir.cwd().openDir(io, base, .{ .iterate = true });
        defer dir.close(io);
        const start = dirs.items.len;
        var lib = false;
        var main = false;
        var nested = false;
        var it = dir.iterate();
        while (try it.next(io)) |entry| {
            const name = entry.name;
            if (entry.kind == .directory) {
                if (name[0] == '.' or eq(name, "vendor") or eq(name, "target")) continue;
                try dirs.append(a, try path.join(a, &.{ base, name }));
            } else if (entry.kind == .file) {
                if (eq(name, "project.bl") and index != 0) nested = true;
                if (eq(name, "lib.bl")) lib = true;
                if (eq(name, "main.bl")) main = true;
            }
        }
        if (nested) {
            dirs.shrinkRetainingCapacity(start);
            continue;
        }
        std.mem.sortUnstable(S, dirs.items[start..], {}, less);
        if (!lib and !main) continue;
        const src = index != 0 and eq(path.basename(base), "src");
        const owner = if (src) path.dirname(base).? else base;
        const name = path.basename(owner);
        const key = try a.dupe(u8, name);
        std.mem.replaceScalar(u8, key, '-', '_');
        const slot = try found.getOrPut(a, key);
        const p = slot.value_ptr;
        if (!slot.found_existing) {
            p.* = .{ .name = name, .dir = owner };
        } else if (!eq(owner, p.dir)) {
            why.* = try std.fmt.allocPrint(a, "packages in {s} and {s} both have the crate name {s}", .{ p.dir, owner, key });
            return error.DuplicatePackageName;
        }
        if (lib and p.lib == null) p.lib = if (src) "src/lib.bl" else "lib.bl";
        if (main and p.main == null) p.main = if (src) "src/main.bl" else "main.bl";
    }
    return found.values();
}

const Tag = lexer.TokenTag;
const Names = std.StringArrayHashMapUnmanaged(void);

/// Reads only what lies in the package, whatever a `#[path]` says.
const Reader = struct {
    io: Io,
    root: S,

    fn read(a: A, file: []const u8) anyerror![]const u8 {
        const self = current orelse return error.NoSourceRoot;
        return Io.Dir.cwd().readFileAlloc(self.io, try self.canonical(a, file), a, .limited(64 << 20));
    }
    fn canonical(self: Reader, a: A, file: []const u8) ![]const u8 {
        const real = try Io.Dir.cwd().realPathFileAlloc(self.io, file, a);
        if (below(self.root, real) == null) return error.OutsideSourceRoot;
        return real;
    }
};
/// `Dir.child` takes a plain function.
threadlocal var current: ?Reader = null;
fn enter(reader: ?Reader) ?Reader {
    defer current = reader;
    return current;
}

const Walk = struct {
    reader: Reader,
    testing: bool,
    names: Names = .empty,
    visited: std.StringHashMapUnmanaged(void) = .empty,

    fn scanFile(w: *Walk, a: A, file: S, bytes: S, dir: modules.Dir, depth: usize) !void {
        const real = try w.reader.canonical(a, file);
        if ((try w.visited.getOrPut(a, real)).found_existing) return;
        if (depth >= 128) return error.ModuleDepthExceeded;
        const lexed = try lexer.lex(a, bytes);
        const source: Source = .{ .bytes = bytes, .lexed = lexed, .tags = lexed.tokens.items(.tag) };
        try source.scan(a, dir, w, depth);
    }
};

const Source = struct {
    bytes: S,
    lexed: lexer.LexResult,
    tags: []const Tag,

    fn word(s: Source, i: usize) S {
        const text = s.lexed.slice(s.bytes, i);
        return if (s.tags[i] == .raw_ident) text[2..] else text;
    }

    // In use {a::{b, c}, d}, only a and d can be crates.
    fn imports(s: Source, a: A, names: *Names, start: usize) !usize {
        var i = start;
        var depth: usize = 0;
        var head = true;
        while (s.tags[i] != .eof and s.tags[i] != .semi) : (i += 1) {
            const tag = s.tags[i];
            if (tag == .l_brace) {
                if (!head) depth += 1;
            } else if (tag == .r_brace) {
                if (depth > 0) depth -= 1;
                head = false;
            } else if (tag == .comma) {
                head = depth == 0;
            } else if (head and tag != .colon_colon) {
                if (tag.isIdentLike()) try names.put(a, s.word(i), {});
                head = false;
            }
        }
        return i;
    }

    fn inactive(s: Source, i: usize, testing: bool) bool {
        const tags = s.tags[i..];
        if (tags.len < 7 or tags[1] != .l_bracket or !eq(s.word(i + 2), "cfg") or tags[3] != .l_paren) return false;
        if (eq(s.word(i + 4), "test") and tags[5] == .r_paren and tags[6] == .r_bracket) return !testing;
        return testing and tags.len >= 10 and eq(s.word(i + 4), "not") and tags[5] == .l_paren and eq(s.word(i + 6), "test") and tags[7] == .r_paren and tags[8] == .r_paren and tags[9] == .r_bracket;
    }

    fn afterItem(s: Source, start: usize) usize {
        var depth: usize = 0;
        var i = start;
        while (s.tags[i] != .eof) : (i += 1) {
            const tag = s.tags[i];
            if (depth == 0 and tag == .semi) return i + 1;
            if (tag == .l_brace or tag == .l_bracket or tag == .l_paren) depth += 1;
            if (tag == .r_brace or tag == .r_bracket or tag == .r_paren) {
                if (depth == 0) return i;
                depth -= 1;
                if (depth == 0 and tag == .r_brace) return i + 1;
            }
        }
        return i;
    }

    fn scan(s: Source, a: A, root: modules.Dir, walk: *Walk, depth: usize) anyerror!void {
        var dir = root;
        var parents: std.ArrayList(modules.Dir) = .empty;
        const tags = s.tags;
        var i: usize = 0;
        while (tags[i] != .eof) {
            const tag = tags[i];
            if (tag == .pound and s.inactive(i, walk.testing)) {
                i = s.afterItem(i);
                continue;
            }
            if (tag == .kw_use) {
                i = try s.imports(a, &walk.names, i + 1);
                continue;
            }
            if (tag == .kw_mod and tags[i + 1].isIdentLike() and (tags[i + 2] == .semi or tags[i + 2] == .l_brace)) {
                const inline_ = tags[i + 2] == .l_brace;
                var explicit: ?S = null;
                if (i >= 6 and tags[i - 6] == .pound and tags[i - 5] == .l_bracket and eq(s.word(i - 4), "path") and tags[i - 3] == .eq and (tags[i - 2] == .str_lit or tags[i - 2] == .raw_str_lit) and tags[i - 1] == .r_bracket)
                    explicit = try lexer.unescapeStringLit(a, s.word(i - 2), tags[i - 2]);
                const child = dir.child(a, a, s.word(i + 1), explicit, inline_, Reader.read) catch |err| {
                    // Name collection reports missing modules after evaluating cfg.
                    if (err != error.FileNotFound) return err;
                    i += 3;
                    continue;
                };
                if (inline_) {
                    try parents.append(a, dir);
                    dir = child.dir;
                } else try walk.scanFile(a, child.file.?, child.source.?, child.dir, depth + 1);
                i += 3;
                continue;
            }
            if (tag == .l_brace) try parents.append(a, dir);
            if (tag == .r_brace) dir = parents.pop() orelse root;
            if (tag.isIdentLike() and tags[i + 1] == .colon_colon) {
                if (i < 2 or tags[i - 1] != .colon_colon or !tags[i - 2].isAnyKeywordOrIdent())
                    try walk.names.put(a, s.word(i), {});
            }
            i += 1;
        }
    }
};

pub fn references(a: A, io: Io, member: Member, testing: bool) ![]const S {
    var walk: Walk = .{ .reader = .{ .io = io, .root = try Io.Dir.cwd().realPathFileAlloc(io, member.dir, a) }, .testing = testing };
    const previous = enter(walk.reader);
    defer _ = enter(previous);
    for ([_]?S{ member.lib, member.main }) |entry| {
        const file = try path.join(a, &.{ member.dir, entry orelse continue });
        try walk.scanFile(a, file, try Reader.read(a, file), .root(file), 0);
    }
    return walk.names.keys();
}

test "rust.package discover entries and follow only named modules and first path segments" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const io = t.io;
    for ([_]S{ "app/src", "vendor", "nested", "libs/a", "libs/b" }) |dir| try tmp.dir.createDirPath(io, dir);
    for ([_]S{ "vendor/main.bl", "nested/project.bl", "nested/lib.bl", "libs/a/lib.bl", "libs/b/main.bl" }) |file|
        try tmp.dir.writeFile(io, .{ .sub_path = file, .data = "" });
    try tmp.dir.writeFile(io, .{ .sub_path = "app/src/main.bl", .data =
        \\use {a::{b, c}, d as renamed};
        \\mod part;
        \\#[cfg(test)] mod tests { use testlib; }
        \\fn main() { f::g::h("ignored::"); } // ignored::
    });
    try tmp.dir.writeFile(io, .{ .sub_path = "app/src/part.bl", .data = "use r#type; use crate::b;" });
    try tmp.dir.writeFile(io, .{ .sub_path = "app/src/unused.bl", .data = "use unused;" });
    const root = try tmp.dir.realPathFileAlloc(io, ".", a);
    var why: S = "";
    const all = try members(a, io, root, &why);
    try t.expectEqual(3, all.len);
    const app = for (all) |p| {
        if (eq(p.name, "app")) break p;
    } else return error.TestUnexpectedResult;
    try t.expectEqualStrings("src/main.bl", app.main.?);
    const deps = try references(a, io, app, false);
    try t.expectEqual(4, deps.len);
    for (deps, [_]S{ "a", "d", "type", "f" }) |actual, expected| try t.expectEqualStrings(expected, actual);
    try t.expectEqual(5, (try references(a, io, app, true)).len);
    try tmp.dir.createDirPath(io, "other/a");
    try tmp.dir.writeFile(io, .{ .sub_path = "other/a/main.bl", .data = "" });
    try t.expectError(error.DuplicatePackageName, members(a, io, root, &why));
    for ([_]S{ "libs", "other" }) |folder|
        try t.expect(std.mem.find(u8, why, try path.join(a, &.{ folder, "a" })) != null);
}
