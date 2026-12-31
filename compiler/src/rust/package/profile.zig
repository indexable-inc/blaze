//! Which runtime checks a package is compiled with: `[profile.dev]` or `[profile.release]` of the workspace's root
//! manifest, and what it says for one package. Programs of build scripts and of macros do not take it. Their outputs
//! are shared by all projects.
const std = @import("std");
const m = @import("model.zig");
const cfg = @import("cfg.zig");
const toml = @import("toml.zig");
const semver = @import("semver.zig");
const S = m.S;
const A = std.mem.Allocator;
const mem = std.mem;
const enums = std.enums;

pub const Section = enum { dev, release };

/// The cfgs that follow one key of a profile.
const Key = enum {
    @"overflow-checks",
    @"debug-assertions",

    fn cfgs(k: Key) []const S {
        return switch (k) {
            .@"overflow-checks" => &.{"overflow_checks"},
            .@"debug-assertions" => &.{ "debug_assertions", "ub_checks" },
        };
    }
};

pub const Checks = struct {
    on: std.EnumArray(Key, bool) = .initFill(true),
    specified: std.EnumSet(Key) = .empty,
    pub const none: Checks = .{
        .on = .initFill(false),
        .specified = .init(.{ .@"overflow-checks" = true, .@"debug-assertions" = true }),
    };
    pub const arithmetic: Checks = .{
        .on = .init(.{ .@"overflow-checks" = true, .@"debug-assertions" = false }),
        .specified = .init(.{ .@"overflow-checks" = true, .@"debug-assertions" = true }),
    };

    pub fn has(c: Checks, flag: S) bool {
        for (enums.values(Key)) |k| for (k.cfgs()) |x| if (eq(x, flag)) return c.on.get(k);
        return true;
    }

    /// Resolves `flag` against explicit manifest overrides first, falling back to `base` when unspecified.
    pub fn hasFor(c: Checks, base: cfg.Profile, flag: S) bool {
        for (enums.values(Key)) |k| {
            for (k.cfgs()) |x| {
                if (eq(x, flag)) return if (c.specified.contains(k)) c.on.get(k) else base.has(flag);
            }
        }
        return true;
    }
};

pub const Rule = struct {
    section: Section = .dev,
    of: union(enum) { all, others, one: struct { name: S, version: ?semver.Req } },
    key: Key,
    on: bool,
};

fn eq(x: S, y: S) bool {
    return mem.eql(u8, x, y);
}

pub fn read(a: A, tables: []const toml.Table) ![]const Rule {
    var out: std.ArrayList(Rule) = .empty;
    for (tables) |t| {
        if (t.path.len < 2 or !eq(t.path[0], "profile")) continue;
        const section: Section = if (eq(t.path[1], "dev"))
            .dev
        else if (eq(t.path[1], "release"))
            .release
        else
            continue;
        const one = t.path.len == 4 and eq(t.path[2], "package");
        if (t.path.len != 2 and !one) continue;
        for (enums.values(Key)) |key| {
            const f = t.field(@tagName(key)) orelse continue;
            const on = !f.quoted and f.array == null and eq(f.value, "true");
            if (!on and (f.quoted or f.array != null or !eq(f.value, "false"))) return error.ManifestProfile;
            try out.append(a, .{
                .section = section,
                .of = if (!one) .all else if (eq(t.path[3], "*")) .others else try package(a, t.path[3]),
                .key = key,
                .on = on,
            });
        }
    }
    return out.items;
}

/// `name`, `name@1.2` or `name:1.2`. A package named by its source's address is refused.
fn package(a: A, spec: S) !@FieldType(Rule, "of") {
    if (mem.findAny(u8, spec, "/#") != null) return error.UnsupportedProfilePackage;
    const at = mem.findAny(u8, spec, "@:") orelse return .{ .one = .{ .name = spec, .version = null } };
    const version = spec[at + 1 ..];
    const core_end = mem.findAny(u8, version, "-+") orelse version.len;
    const full = mem.countScalar(u8, version[0..core_end], '.') == 2;
    const req = try mem.concat(a, u8, &.{ if (full) "=" else "", version, if (full) "" else ".*" });
    return .{ .one = .{ .name = spec[0..at], .version = try .parse(req) } };
}

/// `*` is every package that is not a member of the workspace. The rule that names the package wins, then `*`.
pub fn of(rules: []const Rule, p: m.Package, member: bool) !Checks {
    return ofFor(rules, .dev, p, member);
}

/// Evaluates manifest rules for the active build profile (`[profile.dev]` for `.dev`, `[profile.release]` otherwise).
pub fn ofFor(rules: []const Rule, base: cfg.Profile, p: m.Package, member: bool) !Checks {
    const section: Section = if (base == .dev) .dev else .release;
    var out: Checks = .{};
    for (enums.values(std.meta.Tag(@FieldType(Rule, "of")))) |rank| {
        for (rules) |r| {
            if (r.section != section or r.of != rank) continue;
            const holds = switch (r.of) {
                .all => true,
                .others => !member,
                .one => |x| eq(x.name, p.name) and (x.version == null or x.version.?.matches(try .parse(p.version))),
            };
            if (holds) {
                out.on.set(r.key, r.on);
                out.specified.insert(r.key);
            }
        }
    }
    return out;
}

test "rust.package a manifest's profile chooses the checks of each package" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const rules = try read(a, try toml.parse(a,
        \\[profile.release]
        \\overflow-checks = true
        \\[profile.dev.package.fast]
        \\overflow-checks = false
        \\[profile.dev.package."*"]
        \\debug-assertions = false
        \\overflow-checks = true
        \\[profile.dev.package."old@1.2"]
        \\debug-assertions = true
        \\[profile.dev.package."pre@1.2.3-rc.1"]
        \\overflow-checks = false
        \\[profile.dev]
        \\overflow-checks = false
        \\opt-level = 1
    ));
    for ([_]struct { name: S, version: S = "1.0.0", member: bool = false, overflow: bool, debug: bool }{
        .{ .name = "app", .member = true, .overflow = false, .debug = true },
        .{ .name = "other", .overflow = true, .debug = false },
        .{ .name = "fast", .overflow = false, .debug = false },
        .{ .name = "old", .version = "1.2.7", .overflow = true, .debug = true },
        .{ .name = "old", .version = "1.3.0", .overflow = true, .debug = false },
        .{ .name = "pre", .version = "1.2.3-rc.1", .overflow = false, .debug = false },
        .{ .name = "pre", .version = "1.2.3-rc.2", .overflow = true, .debug = false },
    }) |c| {
        const got = try of(rules, .{ .name = c.name, .version = c.version }, c.member);
        try t.expectEqual([4]bool{ c.overflow, c.debug, c.debug, true }, .{
            got.has("overflow_checks"), got.has("debug_assertions"), got.has("ub_checks"),
            got.has("unix"),
        });
    }
    for ([_]struct { S, anyerror }{
        .{ "[profile.dev]\noverflow-checks = \"true\"", error.ManifestProfile },
        .{ "[profile.dev]\ndebug-assertions = 1", error.ManifestProfile },
        .{ "[profile.release]\noverflow-checks = \"false\"", error.ManifestProfile },
        .{ "[profile.dev.package.\"https://a.b/c#d\"]\noverflow-checks = false", error.UnsupportedProfilePackage },
    }) |c| try t.expectError(c[1], read(a, try toml.parse(a, c[0])));

    // `[profile.release]` applies to `.optimized` (`--opt speed`) and `.release`, never `.dev`.
    const rel_rules = try read(a, try toml.parse(a,
        \\[profile.release]
        \\overflow-checks = false
        \\[profile.release.package.checked]
        \\overflow-checks = true
        \\debug-assertions = true
        \\[profile.dev]
        \\overflow-checks = true
        \\debug-assertions = false
    ));
    const app_opt = try ofFor(rel_rules, .optimized, .{ .name = "app", .version = "1.0.0" }, true);
    try t.expectEqual([4]bool{ false, false, false, true }, .{
        app_opt.hasFor(.optimized, "overflow_checks"),
        app_opt.hasFor(.optimized, "debug_assertions"),
        app_opt.hasFor(.optimized, "ub_checks"),
        app_opt.hasFor(.optimized, "unix"),
    });
    const checked_opt = try ofFor(rel_rules, .optimized, .{ .name = "checked", .version = "1.0.0" }, false);
    try t.expectEqual([3]bool{ true, true, true }, .{
        checked_opt.hasFor(.optimized, "overflow_checks"),
        checked_opt.hasFor(.optimized, "debug_assertions"),
        checked_opt.hasFor(.optimized, "ub_checks"),
    });
    const app_dev = try ofFor(rel_rules, .dev, .{ .name = "app", .version = "1.0.0" }, true);
    try t.expectEqual([3]bool{ true, false, false }, .{
        app_dev.hasFor(.dev, "overflow_checks"),
        app_dev.hasFor(.dev, "debug_assertions"),
        app_dev.hasFor(.dev, "ub_checks"),
    });
    // Without a `[profile.release]` override, `.optimized` preserves arithmetic overflow checks.
    const empty_opt = try ofFor(&.{}, .optimized, .{ .name = "app", .version = "1.0.0" }, true);
    try t.expectEqual([3]bool{ true, false, false }, .{
        empty_opt.hasFor(.optimized, "overflow_checks"),
        empty_opt.hasFor(.optimized, "debug_assertions"),
        empty_opt.hasFor(.optimized, "ub_checks"),
    });
}
