const std = @import("std");
const builtin = @import("builtin");
pub const S = []const u8;
pub const Edition = @import("../ids.zig").Edition;
const enums = std.enums;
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
    /// What is at `path` was fetched by its commit, so somebody else maintains it.
    fetched: bool = false,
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
/// Those of rustc's lints that are errors until something allows them and that Blaze has, by rustc's names.
pub const Lint = enum {
    /// A number that its type cannot hold.
    overflowing_literals,
    /// `mut` before a parameter of a trait's function that has no body.
    patterns_in_fns_without_body,
    /// `#[repr(u8, u16)]`.
    conflicting_repr_hints,

    /// Whether it names what rustc means to refuse for good one day. rustc then has it in the group of that name, and
    /// also speaks of it in what a macro of another crate writes.
    pub fn futureIncompatible(lint: Lint) bool {
        return switch (lint) {
            .overflowing_literals => false,
            .patterns_in_fns_without_body, .conflicting_repr_hints => true,
        };
    }

    /// Whether `name` is its own or that of its group. A manifest can write it with hyphens.
    pub fn answers(lint: Lint, name: S) bool {
        return same(name, @tagName(lint)) or (lint.futureIncompatible() and same(name, "future_incompatible"));
    }

    fn same(written: S, name: S) bool {
        if (written.len != name.len) return false;
        for (written, name) |x, y| if (x != y and (x != '-' or y != '_')) return false;
        return true;
    }
};
/// What an attribute or a line of a manifest writes for a lint, by rustc's names.
pub const Level = enum {
    allow,
    warn,
    expect,
    deny,
    forbid,

    pub fn ruling(level: Level) Ruling {
        return switch (level) {
            .allow, .warn, .expect => .allowed,
            .deny => .wrong,
            .forbid => .forbidden,
        };
    }
};
/// What becomes of code that a lint names.
pub const Ruling = enum(u2) {
    wrong,
    allowed,
    /// Wrong, and nothing inside can allow it.
    forbidden,

    /// What counts where `inner` is said inside of `outer`, or after it. Null says nothing.
    pub fn within(inner: ?Ruling, outer: ?Ruling) ?Ruling {
        return if (outer == .forbidden) outer else inner orelse outer;
    }
};
/// What is said of the lints of a package, before the attributes in its code.
pub const Lints = union(enum) {
    /// Somebody else maintains the package, so no lint speaks of it, whatever its code says.
    capped,
    ruled: std.EnumArray(Lint, Ruling),

    /// Where nothing speaks of them.
    pub const unsaid: Lints = .{ .ruled = .initFill(.wrong) };

    /// Another number for each value, for the keys of what is kept.
    pub fn code(lints: Lints) u8 {
        comptime std.debug.assert(enums.values(Lint).len < 4);
        var out: u8 = 0;
        switch (lints) {
            .capped => out = std.math.maxInt(u8),
            .ruled => |ruled| for (ruled.values) |ruling| {
                out = out << 2 | @backingInt(ruling);
            },
        }
        return out;
    }
};

/// Whether an attribute or a manifest asks for `name` as an error, and a successful check cannot promise it. A group
/// has other lints too.
pub fn uncheckedLint(name: S, level: Level) bool {
    if (level.ruling() == .allowed) return false;
    for (enums.values(Lint)) |lint| if (Lint.same(name, @tagName(lint))) return false;
    return true;
}

pub const Package = struct {
    lints: Lints = .unsaid,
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

test "rust.package each ruling of the lints has a number of its own" {
    var seen: std.StaticBitSet(256) = .empty;
    seen.set((Lints{ .capped = {} }).code());
    const rulings = enums.values(Ruling);
    // Each digit of the number is the ruling of one lint.
    for (0..try std.math.powi(usize, rulings.len, enums.values(Lint).len)) |number| {
        var ruled: std.EnumArray(Lint, Ruling) = undefined;
        var rest = number;
        for (&ruled.values) |*ruling| {
            ruling.* = rulings[rest % rulings.len];
            rest /= rulings.len;
        }
        const lints: Lints = .{ .ruled = ruled };
        try std.testing.expect(!seen.isSet(lints.code()));
        seen.set(lints.code());
    }
}
