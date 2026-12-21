const std = @import("std");
const testing = std.testing;
const cas = @import("../../cas.zig");
const manifest = @import("../manifest.zig");
const Workspace = @import("../../sema/workspace/mod.zig").Workspace;
const resolve = @import("../../sema/resolve/mod.zig");

pub fn workspaceDependencies() !void {
    const gpa = testing.allocator;
    var m = try manifest.parse(gpa,
        \\[lib]
        \\name = "custom"
        \\path = "custom.rs"
        \\[workspace.dependencies]
        \\matcher = { path = "crates/matcher" }
        \\[dependencies]
        \\matcher.workspace = true
    );
    defer m.deinit(gpa);
    try testing.expectEqualStrings("custom", m.lib_name.?);
    try testing.expectEqualStrings("custom.rs", m.lib_path.?);
    try testing.expectEqualStrings("crates/matcher", m.findWorkspaceDependency("matcher").?.path.?);
    try testing.expect(m.findDependency("matcher").?.workspace);
}

pub fn lockVersions() !void {
    const gpa = testing.allocator;
    try testing.expect(manifest.matchesVersionPrefix("1.0.0", "1"));
    try testing.expect(!manifest.matchesVersionPrefix("10.0.0", "1"));
    try testing.expect(manifest.matchesVersionPrefix("1.2.0", "1.2"));
    try testing.expect(!manifest.matchesVersionPrefix("1.20.0", "1.2"));
    var m = try manifest.parse(gpa,
        \\[package]
        \\name = "probe"
        \\version.workspace = true
        \\description = "a\nb\"c\\d"
        \\[workspace]
        \\exclude = ["vendor", "tools"]
        \\[dependencies]
        \\foo = { version = "1", default-features = false }
        \\[dependencies.bar]
        \\version = "2"
        \\default-features = false
    );
    defer m.deinit(gpa);
    try testing.expect(m.package.inherits.contains(.version));
    try testing.expectEqualStrings("a\nb\"c\\d", m.package.description);
    try testing.expectEqual(2, m.workspace_exclude.items.len);
    try testing.expectEqualStrings("vendor", m.workspace_exclude.items[0]);
    try testing.expectEqualStrings("tools", m.workspace_exclude.items[1]);
    try testing.expect(!m.findDependency("foo").?.default_features);
    try testing.expect(!m.findDependency("bar").?.default_features);
}

pub fn patchAliases() !void {
    const gpa = testing.allocator;
    var m = try manifest.parse(gpa,
        \\[patch.crates-io]
        \\rustc-std-workspace-core = { path = 'rustc-std-workspace-core' }
        \\alias = { package = "actual", path = "local/actual" }
        \\[patch.crates-io.dotted]
        \\path = 'local/dotted'
        \\[patch."https://github.com/rust-lang/crates.io-index"]
        \\indexed = { path = "local/indexed" }
        \\[patch.other]
        \\ignored = { path = "other" }
    );
    defer m.deinit(gpa);
    try testing.expectEqual(4, m.patches.items.len);
    for (m.patches.items, [_][]const u8{ "rustc-std-workspace-core", "alias", "dotted", "indexed" }, [_][]const u8{ "rustc-std-workspace-core", "local/actual", "local/dotted", "local/indexed" }) |patch, name, path| {
        try testing.expectEqualStrings(name, patch.name);
        try testing.expectEqualStrings(path, patch.path.?);
    }
    try testing.expectEqualStrings("actual", m.patches.items[1].package.?);
}

pub fn vendorCycles() !void {
    const gpa = testing.allocator;
    const start = "[source.crates-io]\nreplace-with = 'vendored-sources'\n[source.vendored-sources]\n";
    var direct = try manifest.parseCargoConfig(gpa, start ++
        \\directory = 'vendor'
        \\[patch.crates-io]
        \\local = { path = 'fork' }
    );
    defer direct.deinit(gpa);
    try testing.expectEqualStrings("vendor", direct.vendoredDirectory().?);
    try testing.expectEqual(1, direct.patches.items.len);
    try testing.expectEqualStrings("fork", direct.patches.items[0].path.?);
    var chain = try manifest.parseCargoConfig(gpa, start ++
        \\replace-with = "mirror"
        \\[source.mirror]
        \\directory = "mirror/files"
    );
    defer chain.deinit(gpa);
    try testing.expectEqualStrings("mirror/files", chain.vendoredDirectory().?);
    var cycle = try manifest.parseCargoConfig(gpa, start ++ "replace-with = 'crates-io'");
    defer cycle.deinit(gpa);
    try testing.expect(cycle.vendoredDirectory() == null);
}

pub fn inheritedSources() !void {
    const gpa = testing.allocator;
    const io = testing.io;
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.createDirPath(io, ".cargo");
    try tmp.dir.writeFile(io, .{ .sub_path = ".cargo/config.toml", .data =
        \\[source.crates-io]
        \\replace-with = 'local'
        \\[source.local]
        \\directory = 'vendor'
        \\[patch.crates-io]
        \\fixture-config = { path = 'config-fork' }
    });
    try tmp.dir.writeFile(io, .{ .sub_path = "Cargo.toml", .data =
        \\[workspace]
        \\members = ["member"]
        \\[patch.crates-io]
        \\fork = { package = "fixture-patched", path = 'local-fork' }
    });
    try tmp.dir.createDirPath(io, "member/src");
    try tmp.dir.writeFile(io, .{ .sub_path = "member/src/lib.rs", .data = "pub struct Root;" });
    try tmp.dir.writeFile(io, .{ .sub_path = "member/Cargo.toml", .data =
        \\[package]
        \\name = "fixture-member"
        \\version = "1.0.0"
        \\[dependencies]
        \\fixture-vendor = "1"
        \\renamed = { package = "fixture-patched", version = "1" }
        \\fixture-config = "1"
    });
    inline for (.{ "vendor/unusual", "local-fork", "config-fork", "vendor/fixture-vendor", "vendor/fixture-patched" }, .{ "fixture-vendor", "fixture-patched", "fixture-config", "unrelated", "fixture-patched" }) |dir, name| {
        try tmp.dir.createDirPath(io, dir ++ "/src");
        try tmp.dir.writeFile(io, .{ .sub_path = dir ++ "/Cargo.toml", .data = "[package]\nname = \"" ++ name ++ "\"\nversion = \"1.0.0\"\n" });
        try tmp.dir.writeFile(io, .{ .sub_path = dir ++ "/src/lib.rs", .data = "pub struct Item;" });
    }
    const path = try tmp.dir.realPathFileAlloc(io, "member/src/lib.rs", gpa);
    defer gpa.free(path);
    for ([_]bool{ false, true }) |locked| {
        if (locked) {
            try tmp.dir.writeFile(io, .{ .sub_path = "Cargo.lock", .data =
                \\version = 4
                \\[[package]]
                \\name = "fixture-vendor"
                \\version = "1.0.0"
                \\source = "registry+https://github.com/rust-lang/crates.io-index"
                \\[[package]]
                \\name = "fixture-patched"
                \\version = "1.0.0"
                \\source = "registry+https://github.com/rust-lang/crates.io-index"
            });
            try tmp.dir.createDirPath(io, "vendor/fixture-vendor-1.0.0");
            try tmp.dir.writeFile(io, .{ .sub_path = "vendor/fixture-vendor-1.0.0/Cargo.toml", .data = "[package]\nname = \"fixture-vendor\"\nversion = \"1.0.1\"\n" });
        }
        var ws = try Workspace.loadFromPathWithOptions(gpa, io, path, .{ .resolve_cargo_lock = locked });
        defer ws.deinit(gpa);
        try testing.expectEqual(4, ws.crates.len);
        try testing.expectEqual(3, ws.crate_dep_edges.items.len);
        for ([_][]const u8{ "vendor/unusual/src/lib.rs", "local-fork/src/lib.rs", "config-fork/src/lib.rs" }) |suffix| {
            for (ws.files.items(.path)) |sym| {
                if (std.mem.endsWith(u8, ws.interner.get(sym), suffix)) break;
            } else return error.MissingDependencySource;
        }
    }

    try tmp.dir.createDirPath(io, "vendor/consumer/src");
    try tmp.dir.writeFile(io, .{ .sub_path = "vendor/consumer/src/lib.rs", .data = "pub struct Consumer;" });
    try tmp.dir.writeFile(io, .{ .sub_path = "vendor/consumer/Cargo.toml", .data =
        \\[package]
        \\name = "consumer"
        \\version = "1.0.0"
        \\[workspace]
        \\[dependencies]
        \\fixture-vendor = "1"
        \\fixture-patched = "1"
    });
    try tmp.dir.writeFile(io, .{ .sub_path = "vendor/consumer/Cargo.lock", .data =
        \\version = 4
        \\[[package]]
        \\name = "fixture-vendor"
        \\version = "1.9.0"
    });
    const nested = try tmp.dir.realPathFileAlloc(io, "vendor/consumer/src/lib.rs", gpa);
    defer gpa.free(nested);
    var consumer = try Workspace.loadFromPathWithOptions(gpa, io, nested, .{ .resolve_cargo_lock = true });
    defer consumer.deinit(gpa);
    try testing.expectEqual(3, consumer.crates.len);
    for (consumer.files.items(.path)) |sym| {
        if (std.mem.endsWith(u8, consumer.interner.get(sym), "local-fork/src/lib.rs")) break;
    } else return error.MissingDependencySource;
}

pub fn sysrootCache() !void {
    const loader = @import("../../sema/workspace/mod.zig").sysroot_loader;
    const gpa = testing.allocator;
    const path = try loader.locateSysroot(gpa, testing.io, ".") orelse return error.MissingSysroot;
    defer gpa.free(path);
    var cache: loader.SysrootCache = .{};
    defer cache.deinit(gpa);
    const ws = try cache.load(gpa, testing.io, path);
    try testing.expectEqual(0, ws.totalParseErrors());
    try loader.verifyModules(ws);
    try testing.expect(ws == try cache.load(gpa, testing.io, path));
}

pub fn vendorSearch() !void {
    const loader = @import("../../sema/workspace/mod.zig").sysroot_loader;
    const gpa = testing.allocator;
    const io = testing.io;
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.createDirPath(io, "library/.cargo");
    try tmp.dir.createDirPath(io, "library/vendor/member");
    try tmp.dir.writeFile(io, .{ .sub_path = "library/.cargo/config.toml", .data = "" });
    const start = try tmp.dir.realPathFileAlloc(io, "library/vendor/member", gpa);
    defer gpa.free(start);
    const library = try loader.locateLibrary(gpa, io, start) orelse return error.MissingLibrary;
    defer gpa.free(library);
    try testing.expectEqualStrings(std.fs.path.dirname(std.fs.path.dirname(start).?).?, library);
}

pub fn optionalPatches() !void {
    const gpa = testing.allocator;
    const io = testing.io;
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.writeFile(io, .{ .sub_path = "Cargo.toml", .data =
        \\[package]
        \\name = "consumer"
        \\version = "1.0.0"
        \\[features]
        \\default = ["dep:active"]
        \\[dependencies]
        \\active = { version = "1", optional = true }
        \\[dependencies.core]
        \\package = "disabled"
        \\version = "1"
        \\optional = true
        \\[patch.crates-io]
        \\active = { path = "active" }
        \\disabled = { path = "disabled" }
    });
    inline for (.{ "active", "disabled" }) |name| {
        try tmp.dir.createDirPath(io, name ++ "/src");
        try tmp.dir.writeFile(io, .{ .sub_path = name ++ "/Cargo.toml", .data = "[package]\nname = \"" ++ name ++ "\"\nversion = \"1.0.0\"\n" });
        try tmp.dir.writeFile(io, .{ .sub_path = name ++ "/src/lib.rs", .data = "" });
    }
    try tmp.dir.createDirPath(io, "src");
    try tmp.dir.writeFile(io, .{ .sub_path = "src/lib.rs", .data = "" });
    const path = try tmp.dir.realPathFileAlloc(io, "src/lib.rs", gpa);
    defer gpa.free(path);
    var ws = try Workspace.loadFromPathWithOptions(gpa, io, path, .{ .resolve_cargo_lock = false });
    defer ws.deinit(gpa);
    try testing.expectEqual(2, ws.crates.len);
    for (ws.files.items(.path)) |sym| {
        if (std.mem.endsWith(u8, ws.interner.get(sym), "/active/src/lib.rs")) break;
    } else return error.MissingDependencySource;
}

pub fn ancestorLock() !void {
    const gpa = testing.allocator;
    const io = testing.io;
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.createDirPath(io, "vendor/consumer-1.0.0/src");
    try tmp.dir.createDirPath(io, ".cargo");
    try tmp.dir.writeFile(io, .{ .sub_path = ".cargo/config.toml", .data =
        \\[source.crates-io]
        \\replace-with = "local"
        \\[source.local]
        \\directory = "vendor"
    });
    // The vendor tree can contain crates used only by other consumers.
    try tmp.dir.createDirPath(io, "vendor/unicode-width-1.0.0/src");
    try tmp.dir.writeFile(io, .{ .sub_path = "vendor/unicode-width-1.0.0/Cargo.toml", .data =
        \\[package]
        \\name = "unicode-width"
        \\version = "1.0.0"
    });
    try tmp.dir.writeFile(io, .{ .sub_path = "vendor/unicode-width-1.0.0/src/lib.rs", .data = "pub struct Width;" });
    try tmp.dir.writeFile(io, .{ .sub_path = "Cargo.lock", .data =
        \\version = 4
        \\[[package]]
        \\name = "consumer"
        \\version = "1.0.0"
        \\source = "registry+https://github.com/rust-lang/crates.io-index"
    });
    const package =
        \\[package]
        \\name = "consumer"
        \\version = "1.0.0"
    ;
    const manifest_path = "vendor/consumer-1.0.0/Cargo.toml";
    try tmp.dir.writeFile(io, .{ .sub_path = manifest_path, .data = package ++ "\n" ++
        \\[features]
        \\default = ["unicode", "plain"]
        \\unicode = ["dep:width"]
        \\plain = []
        \\extra = []
        \\[dependencies]
        \\width = { package = "unicode-width", version = "1", optional = true }
    });
    const source = "vendor/consumer-1.0.0/src/lib.rs";
    try tmp.dir.writeFile(io, .{ .sub_path = source, .data =
        \\#[cfg(feature = "unicode")] fn wide() {}
        \\#[cfg(feature = "plain")] fn narrow() {}
        \\#[cfg(feature = "extra")] fn explicit() {}
    });
    const path = try tmp.dir.realPathFileAlloc(io, source, gpa);
    defer gpa.free(path);
    var ws = try Workspace.loadFromPathWithOptions(gpa, io, path, .{ .resolve_cargo_lock = true, .features = &.{"extra"} });
    defer ws.deinit(gpa);
    try testing.expectEqual(1, ws.crates.len);
    var out = try resolve.resolveWorkspace(gpa, &ws);
    defer out.deinit(gpa);
    try testing.expectEqual(3, out.items.len);
    const explicit = ws.interner.lookup("explicit") orelse return error.MissingBinding;
    try testing.expect(std.mem.indexOfScalar(cas.SymId, out.items.items(.name), explicit) != null);
    const narrow = ws.interner.lookup("narrow") orelse return error.MissingBinding;
    try testing.expect(std.mem.indexOfScalar(cas.SymId, out.items.items(.name), narrow) != null);

    try tmp.dir.writeFile(io, .{ .sub_path = manifest_path, .data = package ++ "\n[dependencies]\nunicode-width = \"1\"\n" });
    try testing.expectError(error.MissingLockedPackage, Workspace.loadFromPathWithOptions(gpa, io, path, .{ .resolve_cargo_lock = true }));
}

pub fn publishedDependency() !void {
    const gpa = testing.allocator;
    const io = testing.io;
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.createDirPath(io, ".cargo");
    try tmp.dir.writeFile(io, .{ .sub_path = ".cargo/config.toml", .data =
        \\[source.crates-io]
        \\replace-with = "local"
        \\[source.local]
        \\directory = "vendor"
    });
    const edge = "[dependencies]\nserial-unix = { version = \"=0.4.0\", path = \"../serial-unix\" }\n";
    inline for (.{ "app", "vendor/serial-0.4.0", "vendor/serial-unix-0.4.0", "vendor/serial-unix" }, .{ "app", "serial", "serial-unix", "decoy" }, .{ "[dependencies]\nserial = \"0.4.0\"\n", edge, "", "" }) |dir, name, deps| {
        try tmp.dir.createDirPath(io, dir ++ "/src");
        try tmp.dir.writeFile(io, .{ .sub_path = dir ++ "/Cargo.toml", .data = "[package]\nname = \"" ++ name ++ "\"\nversion = \"0.4.0\"\n" ++ deps });
        try tmp.dir.writeFile(io, .{ .sub_path = dir ++ "/src/lib.rs", .data = "pub struct Item;" });
    }
    const path = try tmp.dir.realPathFileAlloc(io, "app/src/lib.rs", gpa);
    defer gpa.free(path);
    const lock = "[[package]]\nname = \"serial\"\nversion = \"0.4.0\"\nsource = \"registry+https://github.com/rust-lang/crates.io-index\"\n";
    try tmp.dir.writeFile(io, .{ .sub_path = "Cargo.lock", .data = lock });
    const opts = @import("../../sema/workspace/mod.zig").LoadOptions{ .resolve_cargo_lock = true };
    try testing.expectError(error.MissingLockedPackage, Workspace.loadFromPathWithOptions(gpa, io, path, opts));
    const local = lock ++ "[[package]]\nname = \"serial-unix\"\nversion = \"0.4.0\"\n";
    try tmp.dir.writeFile(io, .{ .sub_path = "Cargo.lock", .data = local });
    try testing.expectError(error.InvalidLockedPackage, Workspace.loadFromPathWithOptions(gpa, io, path, opts));
    try tmp.dir.writeFile(io, .{ .sub_path = "Cargo.lock", .data = local ++ "source = \"registry+https://github.com/rust-lang/crates.io-index\"\n" });
    var ws = try Workspace.loadFromPathWithOptions(gpa, io, path, opts);
    defer ws.deinit(gpa);
    for (ws.files.items(.path)) |sym| {
        if (std.mem.endsWith(u8, ws.interner.get(sym), "vendor/serial-unix-0.4.0/src/lib.rs")) break;
    } else return error.MissingDependencySource;

    // The same path on a local package must still diagnose a missing sibling.
    try tmp.dir.writeFile(io, .{ .sub_path = "app/Cargo.toml", .data = "[package]\nname = \"app\"\nversion = \"0.4.0\"\n" ++ edge });
    try testing.expectError(error.FileNotFound, Workspace.loadFromPathWithOptions(gpa, io, path, opts));
}

/// Nothing in the project says which folder of the repository holds a crate.
pub fn gitDependencies() !void {
    const gpa = testing.allocator;
    const io = testing.io;
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    const commit = "dc0f6a23a3fb6ae34ef117133ec43650450c4b32";
    const repo = "cargo/git/checkouts/outer-1234/dc0f6a2";
    inline for (.{ "app", repo, repo ++ "/impl", repo ++ "/tests/copy" }, .{ "app", "outer", "outer-impl", "outer-impl" }, .{ "[dependencies]\nouter = { git = \"https://example.org/outer\", tag = \"2.0.18\" }\n", "[dependencies]\nouter-impl = { path = \"impl\" }\n", "", "" }) |dir, name, deps| {
        try tmp.dir.createDirPath(io, dir ++ "/src");
        try tmp.dir.writeFile(io, .{ .sub_path = dir ++ "/Cargo.toml", .data = "[package]\nname = \"" ++ name ++ "\"\nversion = \"2.0.18\"\n" ++ deps });
        try tmp.dir.writeFile(io, .{ .sub_path = dir ++ "/src/lib.rs", .data = "pub struct Item;" });
    }
    try tmp.dir.writeFile(io, .{ .sub_path = repo ++ "/tests/Cargo.toml", .data = "[package\nbroken" });
    try tmp.dir.createDirPath(io, repo ++ "/.git");
    try tmp.dir.writeFile(io, .{ .sub_path = repo ++ "/.git/HEAD", .data = commit ++ "\n" });
    const source = "source = \"git+https://example.org/outer?tag=2.0.18#" ++ commit ++ "\"\n";
    try tmp.dir.writeFile(io, .{ .sub_path = "app/Cargo.lock", .data = "[[package]]\nname = \"app\"\nversion = \"2.0.18\"\ndependencies = [\"outer\"]\n" ++
        "[[package]]\nname = \"outer\"\nversion = \"2.0.18\"\n" ++ source ++ "dependencies = [\"outer-impl\"]\n" ++
        "[[package]]\nname = \"outer-impl\"\nversion = \"2.0.18\"\n" ++ source });
    const path = try tmp.dir.realPathFileAlloc(io, "app/src/lib.rs", gpa);
    defer gpa.free(path);
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest; // A block of strings is a POSIX environment.
    const cargo = try tmp.dir.realPathFileAlloc(io, "cargo", gpa);
    defer gpa.free(cargo);
    const home = try std.fmt.allocPrintSentinel(gpa, "CARGO_HOME={s}", .{cargo}, 0);
    defer gpa.free(home);
    const opts = @import("../../sema/workspace/mod.zig").LoadOptions{ .resolve_cargo_lock = true, .environ = .{ .block = .{ .slice = &.{home.ptr} } } };
    // Without the marker Cargo had not finished the checkout.
    try testing.expectError(error.MissingGitCheckout, Workspace.loadFromPathWithOptions(gpa, io, path, opts));
    try tmp.dir.writeFile(io, .{ .sub_path = repo ++ "/.cargo-ok", .data = "" });
    const outer = "[dependencies]\nouter-impl = { git = \"https://example.org/outer\" }\n";
    // `outer` reaches its sibling by path, then by the repository alone.
    for ([_][]const u8{ "[dependencies]\nouter-impl = { path = \"impl\" }\n", outer }) |deps| {
        const text = try std.mem.concat(gpa, u8, &.{ "[package]\nname = \"outer\"\nversion = \"2.0.18\"\n", deps });
        defer gpa.free(text);
        try tmp.dir.writeFile(io, .{ .sub_path = repo ++ "/Cargo.toml", .data = text });
        var ws = try Workspace.loadFromPathWithOptions(gpa, io, path, opts);
        defer ws.deinit(gpa);
        try testing.expectEqual(3, ws.crates.len);
        const file = ws.interner.get(ws.files.items(.path)[ws.crates.get(2).root_file]);
        try testing.expect(std.mem.endsWith(u8, file, "dc0f6a2/impl/src/lib.rs"));
    }
}
