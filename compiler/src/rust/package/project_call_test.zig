//! Tests of the projects that the compiler writes to call a package or to run a cell.
const std = @import("std");
const graph = @import("mod.zig");
const fixture = @import("project_platforms_test.zig");
const Fixture = fixture.Fixture;
const Registry = fixture.Registry;
const chosen = fixture.chosen;
const uses = fixture.uses;
const updateLock = @import("project_platforms.zig").updateLock;
const S = @import("model.zig").S;
const fmt = std.fmt;
const fs = std.fs;
const mem = std.mem;
const t = std.testing;
const join = fs.path.join;

/// Writes the project `call`, which names each package by where it lies.
fn about(f: *Fixture, packages: []const [2]S) !void {
    const a = f.arena.allocator();
    var text: std.ArrayList(u8) = .empty;
    for (packages) |use| {
        const place = try mem.concat(a, u8, &.{ "path:", try fs.path.resolveAlloc(a, &.{ try f.root(), use[1] }) });
        try text.print(a, "{s}: {s}, ", .{ use[0], try std.json.Stringify.valueAlloc(a, place, .{}) });
    }
    try f.write("call/project.bl", try fmt.allocPrint(a, "uses: ({s})", .{text.items}));
}

test "rust.package a project that the compiler wrote about a package chooses as the package does" {
    var f: Fixture = try .init(&.{
        .{ "ws/project.bl", "uses: (lib: \"1.0.0\", pinner: \"1.0.0\")" },
        .{ "ws/app/lib.bl", "pub fn go() { lib::run(); }" },
        .{ "ws/tool/main.bl", "#[cfg(unix)] use pinner::run; fn main() {}" },
        .{ "call/main.bl", "fn main() { target::go(); }" },
    });
    defer f.deinit();
    const a = f.arena.allocator();
    const known: Registry = .{ .f = &f, .place = "registry" };
    try known.publish("foo", "1.2.0", "");
    try known.publish("foo", "1.5.0", "[target.'cfg(unix)'.dependencies]\nnix='1'\n");
    try known.publish("lib", "1.0.0", "[dependencies]\nfoo='1'\n");
    try known.publish("nix", "1.0.0", "");
    try known.publish("pinner", "1.0.0", "[dependencies]\nfoo='=1.2.0'\n");
    var c = try known.cache();
    try updateLock(a, &c, try join(a, &.{ try f.root(), "ws" }));
    try about(&f, &.{.{ "target", "ws/app" }});
    const linux = "x86_64-unknown-linux-gnu";
    for ([_]S{ "call", "ws/app" }) |dir| {
        var fresh = try known.cache();
        const place = try fs.path.resolveAlloc(a, &.{ try f.root(), dir });
        const units = try graph.plan(a, &fresh, place, .{ .host = linux, .target = linux });
        try t.expect(uses(units, "foo"));
        try t.expect(!uses(units, "nix"));
    }
    // This machine's index lacks a pinned version: the call says it as the package does.
    const less: Registry = .{ .f = &f, .place = "less" };
    try less.publish("lib", "1.0.0", "[dependencies]\nfoo='1'\n");
    try less.publish("pinner", "1.0.0", "[dependencies]\nfoo='=1.2.0'\n");
    try less.publish("foo", "1.1.0", "");
    for ([_]S{ "call", "ws/app" }) |dir| {
        var lacking = try less.cache();
        const place = try fs.path.resolveAlloc(a, &.{ try f.root(), dir });
        try t.expectError(error.MissingIndex, graph.plan(a, &lacking, place, .{ .host = linux, .target = linux }));
        const ws = try join(a, &.{ try f.root(), "ws" });
        try t.expectStringEndsWith(lacking.clash, try fmt.allocPrint(a, "\nrun blaze lock {s}", .{ws}));
    }
    // It takes what the package's project has in vendor/, here a crate that no index has.
    try f.write("ws/project.bl", "uses: (lib: \"1.0.0\")");
    try f.write("ws/tool/main.bl", "fn main() {}");
    try f.library("ws/vendor/foo-1.6.0", "foo", "1.6.0", "[dependencies]\nown='1'\n");
    try f.library("ws/vendor/own", "own", "1.0.0", "");
    var vendored = try known.cache();
    try updateLock(a, &vendored, try join(a, &.{ try f.root(), "ws" }));
    var called = try known.cache();
    const units = try graph.plan(a, &called, try join(a, &.{ try f.root(), "call" }), .own);
    try t.expect(uses(units, "own"));
    try t.expectEqualStrings("1.6.0", chosen(units, "foo").?);
}

test "rust.package a project that the compiler wrote leaves the vendor/ of a project without a lock alone" {
    var f: Fixture = try .init(&.{
        .{ "ws/project.bl", "uses: (foo: \"1.6.0\")" },
        .{ "ws/app/lib.bl", "pub fn go() { foo::run(); }" },
        .{ "call/main.bl", "fn main() { target::go(); }" },
    });
    defer f.deinit();
    const a = f.arena.allocator();
    const known: Registry = .{ .f = &f, .place = "registry" };
    try known.publish("foo", "1.6.0", "");
    // `blaze lock` for the call would not look here, so it could not fetch this.
    try f.library("ws/vendor/foo", "foo", "1.6.0", "[dependencies]\nown='1'\n");
    try about(&f, &.{.{ "target", "ws/app" }});
    var fresh = try known.cache();
    const units = try graph.plan(a, &fresh, try join(a, &.{ try f.root(), "call" }), .own);
    try t.expect(uses(units, "foo") and !uses(units, "own"));
}

test "rust.package a project that the compiler wrote about two packages is not bound to the vendor/ of the first" {
    var f: Fixture = try .init(&.{
        .{ "ws/project.bl", "uses: (foo: \"1.6.0\")" },
        .{ "ws/app/lib.bl", "pub fn go() { foo::run(); }" },
        .{ "other/project.bl", "uses: (foo: \"2.0.0\")" },
        .{ "other/kit/lib.bl", "pub fn go() { foo::run(); }" },
        .{ "call/main.bl", "fn main() { target::go(); kit::go(); }" },
    });
    defer f.deinit();
    const a = f.arena.allocator();
    const known: Registry = .{ .f = &f, .place = "registry" };
    try known.publish("foo", "1.6.0", "");
    try known.publish("foo", "2.0.0", "");
    try f.library("ws/vendor/foo", "foo", "1.6.0", "");
    try about(&f, &.{ .{ "target", "ws/app" }, .{ "kit", "other/kit" } });
    for ([_]bool{ false, true }) |locked| {
        var c = try known.cache();
        if (locked) try updateLock(a, &c, try join(a, &.{ try f.root(), "ws" }));
        var fresh = try known.cache();
        const units = try graph.plan(a, &fresh, try join(a, &.{ try f.root(), "call" }), .own);
        try t.expectEqual(5, units.len);
    }
}

test "rust.package a project that the compiler wrote about two packages says that it lacks a crate of the second" {
    var f: Fixture = try .init(&.{
        .{ "ws/project.bl", "uses: (foo: \"1.6.0\")" },
        .{ "ws/app/lib.bl", "pub fn go() { foo::run(); }" },
        .{ "other/project.bl", "uses: (bar: \"1.0.0\")" },
        .{ "other/kit/lib.bl", "pub fn go() { bar::run(); }" },
        .{ "call/main.bl", "fn main() { target::go(); kit::go(); }" },
    });
    defer f.deinit();
    const a = f.arena.allocator();
    const known: Registry = .{ .f = &f, .place = "registry" };
    try known.publish("foo", "1.6.0", "");
    var c = try known.cache();
    try updateLock(a, &c, try join(a, &.{ try f.root(), "ws" }));
    try about(&f, &.{ .{ "target", "ws/app" }, .{ "kit", "other/kit" } });
    const call = try join(a, &.{ try f.root(), "call" });
    var fresh = try known.cache();
    try t.expectError(error.MissingIndex, graph.plan(a, &fresh, call, .own));
    try t.expectStringEndsWith(fresh.clash, try fmt.allocPrint(a, "\nrun blaze lock {s}", .{call}));
}

test "rust.package a project that the compiler wrote about a Cargo package leaves the vendor/ of its workspace alone" {
    var f: Fixture = try .init(&.{.{ "call/main.bl", "fn main() { target::run(); }" }});
    defer f.deinit();
    const a = f.arena.allocator();
    const known: Registry = .{ .f = &f, .place = "registry" };
    try known.publish("foo", "1.5.0", "");
    try f.library("ws", "app", "0.1.0", "[dependencies]\nfoo='1'\n");
    try about(&f, &.{.{ "target", "ws" }});
    const call = try join(a, &.{ try f.root(), "call" });
    // First only C sources, then another version.
    try f.write("ws/vendor/foo/foo.c", "int x;");
    for (0..2) |_| {
        var fresh = try known.cache();
        try t.expectEqualStrings("1.5.0", chosen(try graph.plan(a, &fresh, call, .own), "foo").?);
        try f.library("ws/vendor/foo", "foo", "1.2.0", "");
    }
    // What is not here yet, that project can fetch, and a Cargo workspace has no `blaze lock`.
    try f.library("ws", "app", "0.1.0", "[dependencies]\nbar='1'\n");
    var lacking = try known.cache();
    try t.expectError(error.MissingIndex, graph.plan(a, &lacking, call, .own));
    try t.expectStringEndsWith(lacking.clash, try fmt.allocPrint(a, "\nrun blaze lock {s}", .{call}));
}
