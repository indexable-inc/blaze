const std = @import("std");
const builtin = @import("builtin");
pub const S = []const u8;
pub const Edition = @import("../ids.zig").Edition;
pub const Patch = struct {
    package: S,
    source: union(enum) { path: S, git },
};
pub const Dep = struct {
    name: S,
    package: S,
    /// The manifest says `package`, so code uses `name`, also where the two are the same. Without it, code uses the
    /// library's own name.
    renamed: bool = false,
    req: S = "*",
    path: ?S = null,
    /// Cargo source identity, including the selector but excluding the resolved commit.
    git: ?S = null,
    features: []const S = &.{},
    optional: bool = false,
    default_features: bool = true,
    target: ?S = null,
    kind: enum { normal, build, dev } = .normal,
};
pub const Feature = struct { name: S, values: []const S };
pub const Target = struct {
    edition: ?Edition = null,
    name: S,
    path: S,
    kind: enum { lib, bin, proc_macro, build, @"test" },
    required: []const S = &.{},
    tests: Tests = .harness,
};
/// Who runs the tests of a target: the library's harness, no one, or the target's own `main`.
pub const Tests = enum { harness, none, own };
pub const overflowing_lint = "overflowing_literals";

/// A Rust error level that a successful check cannot currently promise to enforce.
pub fn uncheckedLint(name: S, level: S) bool {
    return (std.mem.eql(u8, level, "deny") or std.mem.eql(u8, level, "forbid")) and
        !std.mem.eql(u8, name, overflowing_lint);
}

/// What is said of a number that its type cannot hold by Rust's lint `overflowing_literals`.
pub const Overflowing = enum {
    wrong,
    allowed,
    /// Somebody else maintains the package, so no lint speaks of it, whatever its code says.
    capped,
    forbidden,

    /// The level that the attribute `word` sets. A manifest has the same words but `expect`. Null if it is none for
    /// lints.
    pub fn of(word: S) ?Overflowing {
        const Word = enum { allow, warn, expect, deny, forbid };
        return switch (std.meta.stringToEnum(Word, word) orelse return null) {
            .allow, .warn, .expect => .allowed,
            .deny => .wrong,
            .forbid => .forbidden,
        };
    }

    /// The nearest level wins unless an enclosing scope forbids a change.
    pub fn scoped(outer: ?Overflowing, inner: ?Overflowing) ?Overflowing {
        if (outer == .forbidden or outer == .capped or inner == null) return outer;
        return inner;
    }
};
pub const Package = struct {
    /// Of a package that is not of git or a registry.
    overflowing: Overflowing = .wrong,
    unchecked_lints: bool = false,
    limit: @import("../effect.zig").PackageLimit = .{},
    name: S,
    version: S,
    /// A second name by which its programs and tests know its library.
    alias: ?S = null,
    deps: []const Dep = &.{},
    features: []const Feature = &.{},
    links: ?S = null,
    rust_version: ?S = null,
    edition: Edition = .rust2015,
    resolver: u8 = 1,
    targets: []const Target = &.{},
    dir: S = "",
    /// SHA-256 of the registry's archive that `dir` was unpacked from. Null for a package from anywhere else.
    checksum: ?[32]u8 = null,
    env: []const Env = &.{},
    /// The canonical directory of the caller's workspace, for a member of it, or of the repository that a package of
    /// git was fetched with. Its sources may name files there (`reach.zig`). Only `build_reads.zig` and `project.zig`
    /// write it.
    workspace: ?S = null,
    /// The names of what its build script wants to read of the workspace, as the package wrote them. They give nothing.
    wanted_reads: []const S = &.{},
    /// Absolute paths of what its build script reads. Only `build_reads.zig` writes them.
    build_reads: []const S = &.{},
    /// Where its tests want to write in the workspace, as the package wrote it. They give nothing.
    wanted_test_writes: []const S = &.{},
    /// Only `test_writes.zig` writes them.
    test_writes: TestWrites = .{},

    pub fn overflowLevel(p: *const Package) Overflowing {
        return if (p.checksum != null) .capped else p.overflowing;
    }
};
/// Absolute paths of the workspace, whose manifest is project.bl or a Cargo.toml, and of where a package's tests write
/// in it beside their own folders.
pub const TestWrites = struct { root: S = "", paths: []const S = &.{}, project: bool = false };
/// By `name-version`: features that each graph turns on where it has that package. So many graphs can share one build.
pub const Together = std.StringHashMapUnmanaged([]const S);
pub const Env = struct { name: S, value: S };
pub const Request = struct { dep: usize, features: []const S };
pub const Expansion = struct { features: []const S, requests: []const Request };
pub const Node = struct {
    pkg: Package,
    host: bool,
    root: bool,
    features: []const S,
    edges: []const Edge,
    checks: @import("profile.zig").Checks = .{},
};
pub const Edge = struct { dep: usize, node: usize };
/// The triple of this machine, which scripts, macros and the probes of both are for. A system without native programs
/// has the answers of Apple silicon.
pub const machine: S = switch (builtin.os.tag) {
    .linux => switch (builtin.cpu.arch) {
        .aarch64, .x86_64 => @tagName(builtin.cpu.arch) ++ "-unknown-linux-gnu",
        else => "aarch64-apple-darwin",
    },
    .windows => if (builtin.cpu.arch == .x86_64) "x86_64-pc-windows-msvc" else "aarch64-apple-darwin",
    else => "aarch64-apple-darwin",
};
pub const Options = struct {
    use_lock: bool = true,
    /// Neither has a default: a wrong one goes unnoticed on the machine that it names.
    host: S,
    target: S,
    testing: bool = false,
    /// Build the package in the selected directory even if it declares other default members.
    single_package: bool = false,
    features: []const S = &.{},
    all_features: bool = false,
    default_features: bool = true,
    profile: @import("cfg.zig").Profile = .dev,

    /// What this machine builds for itself.
    pub const own: Options = .to(machine);

    /// What this machine builds for `target`.
    pub fn to(target: S) Options {
        return .{ .host = machine, .target = target };
    }

    /// For the packages of Rust's library, which has none of the features that a user names.
    pub fn library(o: Options) Options {
        var x = o;
        x.testing = false;
        x.features = &.{};
        x.all_features = false;
        x.default_features = true;
        return x;
    }
};
