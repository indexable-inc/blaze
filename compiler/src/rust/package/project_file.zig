//! The project.bl schema. Resolution checks version strings against local sources.
const std = @import("std");
const Reader = @import("literal.zig");
const remote = @import("gh_fetch.zig");
const S = []const u8;
const A = std.mem.Allocator;

pub const Project = struct {
    edition: S = "blaze-2027",
    uses: []const Use = &.{},
    packages: []const Override = &.{},
};

pub const Use = struct {
    name: S,
    version: S,
    features: []const S = &.{},
    default_features: bool = true,
};

pub const Override = struct {
    name: S,
    features: []const S = &.{},
};

pub fn parse(a: A, bytes: S, why: *S) !Project {
    var r = try Reader.start(a, bytes, "Project", error.ExpectedProject);
    const Field = enum { edition, uses, packages };
    var seen = std.EnumArray(Field, bool).initFill(false);
    var result: Project = .{};
    while (try r.field(Field, &seen, why)) |field| {
        switch (field) {
            .edition => result.edition = try r.string(),
            .uses => result.uses = try table(&r, Use, why),
            .packages => result.packages = try table(&r, Override, why),
        }
        try r.comma();
    }
    try r.finish(!seen.get(.edition) or !seen.get(.uses) or !seen.get(.packages), error.ExpectedEndOfProject);
    return result;
}

fn table(r: *Reader, comptime Entry: type, why: *S) ![]const Entry {
    if (!r.take(.l_brace)) return error.ExpectedTable;
    var entries: std.StringArrayHashMapUnmanaged(Entry) = .empty;
    while (!r.take(.r_brace)) {
        const name = if (r.take(.ident)) r.lexed.slice(r.bytes, r.i - 1) else try r.string();
        if (name.len == 0) return error.InvalidPackageName;
        for (name) |c| if (!std.ascii.isAlphanumeric(c) and c != '_' and c != '-') return error.InvalidPackageName;
        if (!r.take(.colon)) return error.ExpectedColon;
        const entry = try entries.getOrPut(r.a, name);
        if (entry.found_existing) return error.DuplicateField;
        entry.value_ptr.* = if (Entry == Use) try dependency(r, name, why) else try package(r, name, why);
        try r.comma();
    }
    return entries.values();
}

fn dependency(r: *Reader, name: S, why: *S) !Use {
    var dep: Use = .{ .name = name, .version = "" };
    if (r.take(.l_brace)) {
        const Field = enum { version, features, default_features };
        var seen = std.EnumArray(Field, bool).initFill(false);
        while (try r.field(Field, &seen, why)) |field| {
            switch (field) {
                .version => dep.version = try r.string(),
                .features => dep.features = try features(r),
                .default_features => dep.default_features = if (r.take(.kw_true)) true else if (r.take(.kw_false)) false else return error.ExpectedBoolean,
            }
            try r.comma();
        }
        _ = r.take(.dot_dot);
        if (!r.take(.r_brace)) return error.ExpectedEndOfTable;
        if (!seen.get(.version)) return error.MissingVersion;
    } else dep.version = try r.string();
    if (std.mem.startsWith(u8, dep.version, "github:")) {
        const spec = try remote.parseRemoteSpec(dep.version) orelse return error.InvalidRemoteSpec;
        if (spec.subpath.len != 0) return error.InvalidRemoteSpec;
        if (!remote.isCommit(spec.ref)) {
            why.* = try std.fmt.allocPrint(r.a, "pin {s} to a full 40-digit GitHub commit", .{name});
            return error.ExpectedFullCommit;
        }
    }
    return dep;
}

fn package(r: *Reader, name: S, why: *S) !Override {
    if (!r.take(.l_brace)) return error.ExpectedTable;
    const Field = enum { features };
    var seen = std.EnumArray(Field, bool).initFill(false);
    var result: Override = .{ .name = name };
    while (try r.field(Field, &seen, why)) |field| {
        switch (field) {
            .features => result.features = try features(r),
        }
        try r.comma();
    }
    _ = r.take(.dot_dot);
    if (!r.take(.r_brace)) return error.ExpectedEndOfTable;
    return result;
}

fn features(r: *Reader) ![]const S {
    if (!r.take(.l_bracket)) return error.ExpectedFeatureList;
    var list: std.ArrayList(S) = .empty;
    while (!r.take(.r_bracket)) {
        try list.append(r.a, try r.string());
        if (r.tag() != .r_bracket and !r.take(.comma)) return error.ExpectedComma;
    }
    return list.items;
}

test "project.bl reads external pins and package features" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    var why: S = "";
    const p = try parse(arena.allocator(),
        \\Project {
        \\    uses: {
        \\        serde: {version: "1.0.228", features: ["derive"], default_features: false},
        \\        regex: "1.12.2",
        \\        tool: "github:owner/repo@aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
        \\    },
        \\    packages: {"blaze-gpu": {features: ["metal"]}},
        \\    ..
        \\}
    , &why);
    try t.expectEqualStrings("blaze-2027", p.edition);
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
    try t.expectError(error.UnknownField, parse(a, "Project { deps: {}, .. }", &why));
    for ([_]S{ "deps", "edition", "uses", "packages" }) |name| try t.expect(std.mem.find(u8, why, name) != null);
    try t.expectError(error.UnknownField, parse(a, "Project { uses: {a: {feature: []}}, .. }", &why));
    try t.expect(std.mem.find(u8, why, "default_features") != null);
    try t.expectError(error.ExpectedEndOfProject, parse(a, "Project { .. }; run()", &why));
    try t.expectError(error.ExpectedString, parse(a, "Project { edition: run(), .. }", &why));
    try t.expectError(error.DuplicateField, parse(a, "Project { uses: {a: \"1.0.0\", \"a\": \"2.0.0\"}, .. }", &why));
    try t.expectError(error.ExpectedFullCommit, parse(a, "Project { uses: {a: \"github:user/repo@main\"}, .. }", &why));
}
