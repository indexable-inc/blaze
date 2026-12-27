//! Inventory the project once. Only a reached member needs its source read.
const std = @import("std");
const extensions = @import("../paths.zig").extensions;
const A = std.mem.Allocator;
const Io = std.Io;
const S = []const u8;
const path = std.fs.path;
const mem = std.mem;

pub const Member = struct {
    /// Its folder's name. The code can use it where no package from outside has it.
    short: S,
    /// With the project's name before it. The code can always use it.
    name: S,
    dir: S,
    lib: ?S = null,
    main: ?S = null,
    /// It has a package.bl.
    facts: bool = false,

    pub fn called(p: Member, name: S) bool {
        return eq(p.name, name) or eq(p.short, name);
    }
};

fn eq(x: S, y: S) bool {
    return mem.eql(u8, x, y);
}

fn less(_: void, x: S, y: S) bool {
    return mem.lessThan(u8, x, y);
}

fn whole(a: A, project: S, short: S) !S {
    if (project.len == 0 or eq(short, project)) return short;
    if (mem.startsWith(u8, short, project) and short.len > project.len and short[project.len] == '-') return short;
    return mem.concat(a, u8, &.{ project, "-", short });
}

const Entries = struct {
    folders: std.ArrayList(S) = .empty,
    lib: ?S = null,
    main: ?S = null,
    facts: bool = false,
    /// Another project, or a workspace of Cargo with members of its own.
    other: bool = false,

    fn has(e: Entries, name: S) bool {
        for (e.folders.items) |x| if (eq(x, name)) return true;
        return false;
    }

    fn read(a: A, io: Io, base: S) !Entries {
        const dir = try Io.Dir.cwd().openDir(io, base, .{ .iterate = true });
        defer dir.close(io);
        var out: Entries = .{};
        var it = dir.iterate();
        while (try it.next(io)) |entry| {
            if (entry.kind == .directory) {
                if (searched(entry.name)) try out.folders.append(a, try a.dupe(u8, entry.name));
            } else if (entry.kind == .file) {
                if (eq(entry.name, "project.bl")) out.other = true;
                if (eq(entry.name, "package.bl")) out.facts = true;
                if (eq(entry.name, "Cargo.toml")) out.other = out.other or try workspace(a, io, base);
                inline for (.{ "lib", "main" }) |what| {
                    for (extensions, 0..) |ext, i| {
                        if (!mem.startsWith(u8, entry.name, what) or !eq(entry.name[what.len..], ext)) continue;
                        // A `.rs` file is taken before a `.bl` file of the same name.
                        if (i == 0 or @field(out, what) == null) @field(out, what) = try a.dupe(u8, entry.name);
                    }
                }
            }
        }
        mem.sortUnstable(S, out.folders.items, {}, less);
        return out;
    }
};

/// Whether a folder of this name can hold packages of the project around it.
pub fn searched(name: S) bool {
    return name.len == 0 or (name[0] != '.' and !eq(name, "vendor") and !eq(name, "target"));
}

/// Crate names reserved by the Rust standard library and test harness, never taken by a short project alias.
pub fn reserved(name: S) bool {
    for ([_]S{ "std", "core", "alloc", "proc_macro", "test" }) |taken| if (eq(name, taken)) return true;
    return false;
}

/// Whether Cargo has a workspace of its own in `base`, which is then another project.
pub fn workspace(a: A, io: Io, base: S) !bool {
    const bytes = Io.Dir.cwd().readFileAlloc(
        io,
        try path.join(a, &.{ base, "Cargo.toml" }),
        a,
        .limited(16 << 20),
    ) catch |err| {
        if (err == error.FileNotFound) return false;
        return err;
    };
    var lines = mem.tokenizeAny(u8, bytes, "\r\n");
    while (lines.next()) |line| {
        const rest = mem.cutPrefix(u8, mem.trimStart(u8, line, " \t"), "[workspace") orelse continue;
        if (rest.len != 0 and (rest[0] == ']' or rest[0] == '.')) return true;
    }
    return false;
}

/// Folders of a package that hold its own programs and what they read, never another package.
const own = [_]S{ "src", "tests", "examples", "benches" };

/// A folder with a `lib` or `main` file, directly or in `src/`, is a package. So is one with programs in `src/bin/`.
pub fn members(a: A, io: Io, root: S, project: S, why: *S) ![]const Member {
    var dirs: std.ArrayList(S) = .empty;
    try dirs.append(a, root);
    var found: std.StringArrayHashMapUnmanaged(Member) = .empty;
    var index: usize = 0;
    while (index < dirs.items.len) : (index += 1) {
        const dir = dirs.items[index];
        const here = try Entries.read(a, io, dir);
        if (here.other and index != 0) continue;
        const src: Entries = if (here.has("src")) try .read(a, io, try path.join(a, &.{ dir, "src" })) else .{};
        // `src/` as a folder of packages has none of these files itself.
        const package = here.lib != null or here.main != null or src.lib != null or src.main != null or src.has("bin");
        children: for (here.folders.items) |name| {
            if (package) for (own) |x| if (eq(name, x)) continue :children;
            try dirs.append(a, try path.join(a, &.{ dir, name }));
        }
        if (!package) continue;
        const short = if (index == 0 and project.len != 0) project else path.basename(dir);
        const name = try whole(a, project, short);
        const key = try a.dupe(u8, name);
        mem.replaceScalar(u8, key, '-', '_');
        const slot = try found.getOrPut(a, key);
        if (slot.found_existing) {
            why.* = try std.fmt.allocPrint(a, "packages in {s} and {s} both have the crate name {s}", .{
                slot.value_ptr.dir,
                dir,
                key,
            });
            return error.DuplicatePackageName;
        }
        slot.value_ptr.* = .{
            .short = short,
            .name = name,
            .dir = dir,
            .facts = here.facts,
            .lib = here.lib orelse try inSrc(a, src.lib),
            .main = here.main orelse try inSrc(a, src.main),
        };
    }
    return found.values();
}

fn inSrc(a: A, file: ?S) !?S {
    return try mem.concat(a, u8, &.{ "src/", file orelse return null });
}

test "rust.package discover packages, and no fixture, other project or workspace" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const io = t.io;
    for ([_]S{
        "app/src/main.bl",              "app/src/lib.rs",   "app/src/lib.bl",
        "app/src/part/lib.rs",          "app/package.bl",   "app/tests/one/src/lib.rs",
        "app/examples/two/main.rs",     "app/inner/lib.bl", "vendor/main.bl",
        "nested/project.bl",            "nested/lib.bl",    "other/crates/x/src/lib.rs",
        "tools/src/bin/run.rs",         "src/deep/lib.bl",  "libs/top-b/main.bl",
        "libs/plain/src/no_package.rs",
    }) |file| {
        try tmp.dir.createDirPath(io, path.dirname(file).?);
        try tmp.dir.writeFile(io, .{ .sub_path = file, .data = "" });
    }
    try tmp.dir.writeFile(io, .{ .sub_path = "other/Cargo.toml", .data = " [workspace]\nmembers = ['crates/*']\n" });
    try tmp.dir.writeFile(io, .{
        .sub_path = "tools/Cargo.toml",
        .data = "[package]\nname = 'tools'\nworkspace = '..'\n",
    });
    const root = try tmp.dir.realPathFileAlloc(io, ".", a);
    var why: S = "";
    const all = try members(a, io, root, "top", &why);
    try t.expectEqual(5, all.len);
    for (all, [_][2]S{
        .{ "app", "top-app" },   .{ "tools", "top-tools" }, .{ "inner", "top-inner" }, .{ "top-b", "top-b" },
        .{ "deep", "top-deep" },
    }) |p, want| {
        try t.expectEqualStrings(want[0], p.short);
        try t.expectEqualStrings(want[1], p.name);
    }
    try t.expectEqualStrings("src/main.bl", all[0].main.?);
    try t.expectEqualStrings("src/lib.rs", all[0].lib.?);
    try t.expect(all[0].facts and !all[1].facts);
    try t.expect(all[1].lib == null and all[1].main == null);
    try tmp.dir.createDirPath(io, "libs/app");
    try tmp.dir.writeFile(io, .{ .sub_path = "libs/app/main.bl", .data = "" });
    try t.expectError(error.DuplicatePackageName, members(a, io, root, "", &why));
    try t.expect(mem.find(u8, why, try path.join(a, &.{ "libs", "app" })) != null);
}
