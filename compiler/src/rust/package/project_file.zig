//! The project.bl schema. Resolution checks version strings against local sources.
const std = @import("std");
const Reader = @import("literal.zig");
const remote = @import("gh_fetch.zig");
const editions = @import("../edition.zig");
const S = []const u8;
const A = std.mem.Allocator;
const fmt = std.fmt;
const mem = std.mem;

pub const Project = struct {
    /// The code can write `NAME_json` for the package in the folder `json`. It is also the whole name of its crate.
    name: S = "",
    license: S = "",
    authors: []const S = &.{},
    repository: S = "",
    uses: []const Use = &.{},
    packages: []const Override = &.{},
    /// The packages in .bl whose code is not today's Blaze yet. A package that is moved is taken out.
    older: []const Older = &.{},
};

pub const Older = struct { package: S, edition: editions.Edition };

pub const Use = struct {
    name: S,
    version: S,
    features: []const S = &.{},
    default_features: bool = true,
};

/// Features of a package here that this project turns on, for each program that uses it.
pub const Override = struct {
    name: S,
    features: []const S = &.{},
};

pub fn parse(a: A, bytes: S, why: *S) !Project {
    var r = try Reader.start(a, bytes, why);
    const Field = std.meta.FieldEnum(Project);
    var seen = std.EnumArray(Field, bool).initFill(false);
    var result: Project = .{};
    while (try r.field(Field, &seen)) |field| {
        switch (field) {
            .name => {
                result.name = try r.string();
                for (result.name) |c| {
                    if (!std.ascii.isAlphanumeric(c) and c != '_' and c != '-') return error.InvalidPackageName;
                }
                if (result.name.len == 0) return error.InvalidPackageName;
            },
            .license => result.license = try r.string(),
            .authors => result.authors = try r.strings(),
            .repository => result.repository = try r.string(),
            .uses => result.uses = try table(&r, Use, why),
            .packages => result.packages = try table(&r, Override, why),
            .older => result.older = try older(&r, why),
        }
        try r.comma();
    }
    try r.finish();
    return result;
}

fn table(r: *Reader, comptime Entry: type, why: *S) ![]const Entry {
    try r.open();
    var entries: std.StringArrayHashMapUnmanaged(Entry) = .empty;
    while (!r.take(.r_paren)) {
        const name = try r.key();
        const entry = try entries.getOrPut(r.a, name);
        if (entry.found_existing) return error.DuplicateField;
        entry.value_ptr.* = if (Entry == Use) try dependency(r, name, why) else try package(r, name);
        try r.comma();
    }
    return entries.values();
}

/// `older: ("2024": ["json", "own"])`.
fn older(r: *Reader, why: *S) ![]const Older {
    try r.open();
    var packages: std.StringArrayHashMapUnmanaged(Older) = .empty;
    while (!r.take(.r_paren)) {
        const form = try r.string();
        if (!r.take(.colon)) return error.ExpectedColon;
        const edition = if (mem.eql(u8, form, older_blaze)) .blaze else editions.manifest(form) orelse .blaze2027;
        if (edition == .blaze2027 or mem.startsWith(u8, form, "blaze")) {
            why.* = try fmt.allocPrint(
                r.a,
                "\"{s}\" is no older form. They are 2015, 2018, 2021, 2024 and " ++ older_blaze,
                .{form},
            );
            return error.InvalidEdition;
        }
        for (try r.strings()) |name| {
            const slot = try packages.getOrPut(r.a, name);
            if (slot.found_existing) {
                why.* = try fmt.allocPrint(r.a, "older has {s} twice", .{name});
                return error.DuplicateField;
            }
            slot.value_ptr.* = .{ .package = name, .edition = edition };
        }
        try r.comma();
    }
    return packages.values();
}

/// In `older` the first Blaze has only its date.
pub const older_blaze = "2026.11";

fn dependency(r: *Reader, name: S, why: *S) !Use {
    var dep: Use = .{ .name = name, .version = "" };
    if (r.tag() != .str_lit) {
        try r.open();
        const Field = enum { version, features, default_features };
        var seen = std.EnumArray(Field, bool).initFill(false);
        while (try r.field(Field, &seen)) |field| {
            switch (field) {
                .version => dep.version = try r.string(),
                .features => dep.features = try r.strings(),
                .default_features => dep.default_features = if (r.take(.kw_true))
                    true
                else if (r.take(.kw_false))
                    false
                else
                    return error.ExpectedBoolean,
            }
            try r.comma();
        }
        try r.close();
        if (!seen.get(.version)) return error.MissingVersion;
    } else dep.version = try r.string();
    if (mem.startsWith(u8, dep.version, "github:")) {
        const spec = try remote.parseRemoteSpec(dep.version) orelse return error.InvalidRemoteSpec;
        if (spec.subpath.len != 0) return error.InvalidRemoteSpec;
        if (!remote.isCommit(spec.ref)) {
            why.* = try fmt.allocPrint(r.a, "pin {s} to a full 40-digit GitHub commit", .{name});
            return error.ExpectedFullCommit;
        }
    } else if (mem.startsWith(u8, dep.version, "git+")) {
        const parsed = @import("package_source.zig").Source.parse(dep.version) catch {
            why.* = try fmt.allocPrint(r.a, "pin {s} to a Git URL with a full commit hash", .{name});
            return error.ExpectedFullCommit;
        };
        const g = if (parsed) |s| switch (s) {
            .git => |g| g,
            else => return error.InvalidRemoteSpec,
        } else return error.InvalidRemoteSpec;
        if (!remote.isGitCommit(g.commit)) {
            why.* = try fmt.allocPrint(r.a, "pin {s} to a lowercase Git commit hash", .{name});
            return error.ExpectedFullCommit;
        }
    }
    // Only what the compiler writes itself has this, for a package that a cell or a call names where it lies.
    if (mem.cutPrefix(u8, dep.version, "path:")) |dir| {
        if (!std.fs.path.isAbsolute(dir)) {
            why.* = try fmt.allocPrint(
                r.a,
                "{s}: the code finds a package of this project by its folder's name, so take this line out",
                .{name},
            );
            return error.InvalidVersion;
        }
    }
    return dep;
}

fn package(r: *Reader, name: S) !Override {
    try r.open();
    const Field = enum { features };
    var seen = std.EnumArray(Field, bool).initFill(false);
    var result: Override = .{ .name = name };
    while (try r.field(Field, &seen)) |field| {
        switch (field) {
            .features => result.features = try r.strings(),
        }
        try r.comma();
    }
    try r.close();
    return result;
}

test "project.bl reads external pins and package features" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    var why: S = "";
    const p = try parse(arena.allocator(),
        \\uses: (
        \\    serde: (version: "1.0.228", features: ["derive"], default_features: false),
        \\    regex: "1.12.2",
        \\    tool: "github:owner/repo@aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
        \\),
        \\packages: ("blaze-gpu": (features: ["metal"])),
    , &why);
    try t.expectEqualStrings("derive", p.uses[0].features[0]);
    try t.expect(!p.uses[0].default_features);
    try t.expect(p.uses[1].default_features);
    try t.expectEqualStrings("1.12.2", p.uses[1].version);
    try t.expectEqualStrings("blaze-gpu", p.packages[0].name);
    try t.expectEqualStrings("metal", p.packages[0].features[0]);
}

test "project.bl names unknown fields and refuses code, duplicate names and moving refs" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var why: S = "";
    try t.expectError(error.UnknownField, parse(a, "deps: ()", &why));
    for ([_]S{ "deps", "license", "uses", "packages" }) |name| try t.expect(mem.find(u8, why, name) != null);
    try t.expectError(error.UnknownField, parse(a, "uses: (a: (feature: []))", &why));
    try t.expect(mem.find(u8, why, "default_features") != null);
    try t.expectError(error.ExpectedComma, parse(a, "license: \"MIT\"; run()", &why));
    try t.expectError(error.ExpectedString, parse(a, "license: run()", &why));
    try t.expectError(error.DuplicateField, parse(a, "uses: (a: \"1.0.0\", \"a\": \"2.0.0\")", &why));
    try t.expectError(error.ExpectedFullCommit, parse(a, "uses: (a: \"github:user/repo@main\")", &why));
    try t.expectError(error.ExpectedFullCommit, parse(a, "uses: (a: \"git+https://example.org/repo#main\")", &why));
    const git_ok = try parse(
        a,
        "uses: (a: \"git+ssh://git@example.org/org/repo.git#aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\")",
        &why,
    );
    try t.expectEqualStrings(
        "git+ssh://git@example.org/org/repo.git#aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
        git_ok.uses[0].version,
    );
}

test "project.bl lists the packages in an older form" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var why: S = "";
    const p = try parse(a, "older: (\"2024\": [\"json\", \"own\"], \"2026.11\": [\"view\"])", &why);
    try t.expectEqual(3, p.older.len);
    try t.expectEqual(editions.Edition.rust2024, p.older[1].edition);
    try t.expectEqualStrings("view", p.older[2].package);
    try t.expectEqual(editions.Edition.blaze, p.older[2].edition);
    for ([_]S{ "2027", "blaze-2027", "blaze-2026.11", "2023" }) |form| {
        try t.expectError(error.InvalidEdition, parse(a, try fmt.allocPrint(a, "older: (\"{s}\": [])", .{form}), &why));
        try t.expect(mem.find(u8, why, form) != null);
    }
    try t.expectError(error.DuplicateField, parse(a, "older: (\"2024\": [\"json\"], \"2021\": [\"json\"])", &why));
    try t.expectEqualStrings("older has json twice", why);
}
