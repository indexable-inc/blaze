//! Version windows and exports are data. A registration never promises that
//! the native expander accepts every use of the exported macro.
const std = @import("std");
const S = []const u8;
const max = std.math.maxInt(u32);

pub const PatchKind = enum { builtin, derive, attribute, function };
pub const Declined = enum { disabled, version, expression, not_patched, hygiene_sensitive, unparsed, cfg_on_members, attribute, generics, field_type, shape, format, paste_syntax };
pub const ComptimePatchStats = struct {
    hits: u64 = 0,
    declined: u64 = 0,
    bugs: u64 = 0,
    elided_crates: u64 = 0,
    last_decline: ?Declined = null,

    pub fn decline(self: *@This(), reason: Declined) void {
        self.declined += 1;
        self.last_decline = reason;
    }
};

pub const PatchConfig = struct {
    disable_all: bool = false,
    disabled_crates: []const S = &.{},
    /// Overrides for drivers with dependency resolution. Source-only
    /// transforms target the first supported release window.
    versions: []const Version = &.{},
    pub const Version = struct { crate_name: S, version: S };
};

pub const SemverRange = struct {
    major: u32,
    min_minor: u32,
    min_patch: u32,
    max_minor: u32,
    max_patch: ?u32,

    /// Inclusive endpoints. Only canonical, stable triples are registered.
    pub fn matches(self: @This(), version: S) bool {
        var parts = std.mem.splitScalar(u8, version, '.');
        var triple: [3]u32 = undefined;
        for (&triple) |*n| {
            const digits = parts.next() orelse return false;
            if (digits.len == 0 or digits.len > 10 or (digits.len > 1 and digits[0] == '0')) return false;
            for (digits) |c| if (!std.ascii.isDigit(c)) return false;
            n.* = std.fmt.parseInt(u32, digits, 10) catch return false;
        }
        const major, const minor, const patch = triple;
        return parts.next() == null and major == self.major and
            minor >= self.min_minor and minor <= self.max_minor and
            (minor != self.min_minor or patch >= self.min_patch) and
            (minor != self.max_minor or patch <= (self.max_patch orelse max));
    }
};

fn window(major: u32, lo: u32, first: u32, hi: u32, last: ?u32) SemverRange {
    return .{ .major = major, .min_minor = lo, .min_patch = first, .max_minor = hi, .max_patch = last };
}

pub const PatchEntry = struct {
    crate_name: S,
    kind: PatchKind,
    semver: SemverRange,
    exports: []const S,

    pub fn has(self: *const @This(), name: S) bool {
        for (self.exports) |key| if (std.mem.eql(u8, key, name)) return true;
        return false;
    }
};

fn entry(name: S, kind: PatchKind, range: SemverRange, exports: []const S) PatchEntry {
    return .{ .crate_name = name, .kind = kind, .semver = range, .exports = exports };
}

const more: []const S = &.{ "From", "Into", "Deref", "DerefMut", "AsRef", "AsMut", "Constructor", "Display", "IsVariant", "Add", "Sub" };
pub const PatchRegistry = struct {
    // Keep adjacent rows for the same package, widest export set first.
    pub const entries = [_]PatchEntry{
        entry("std", .builtin, window(1, 0, 0, max, null), &.{ "Debug", "Clone", "Copy", "PartialEq", "Eq", "Hash", "Default", "PartialOrd", "Ord" }),
        entry("serde_derive", .derive, window(1, 0, 100, 0, 299), &.{ "Serialize", "Deserialize" }),
        entry("thiserror-impl", .derive, window(1, 0, 0, 0, 99), &.{"Error"}),
        entry("thiserror-impl", .derive, window(2, 0, 0, 0, 99), &.{"Error"}),
        entry("bytemuck_derive", .derive, window(1, 0, 0, 99, 99), &.{ "Zeroable", "Pod", "NoUninit", "AnyBitPattern", "TransparentWrapper" }),
        entry("paste", .function, window(1, 0, 0, 0, 99), &.{"paste"}),
        entry("tokio-macros", .attribute, window(2, 0, 0, 9, 99), &.{ "main", "test", "main_rt", "test_rt" }),
        entry("clap_derive", .derive, window(4, 4, 0, 9, 99), &.{ "ValueEnum", "Parser", "Subcommand", "Args" }),
        entry("clap_derive", .derive, window(4, 0, 0, 3, null), &.{"ValueEnum"}),
        entry("strum_macros", .derive, window(0, 26, 0, 28, 99), &.{ "AsRefStr", "IntoStaticStr", "EnumCount", "Display", "EnumString", "EnumIter", "VariantNames", "FromRepr" }),
        entry("derive_more", .derive, window(1, 0, 0, max, null), more),
        entry("derive_more", .derive, window(2, 0, 0, 9, 99), more),
        entry("zerocopy-derive", .derive, window(0, 8, 0, 8, 66), &.{ "FromBytes", "IntoBytes", "Immutable", "KnownLayout", "Unaligned" }),
        entry("num_enum_derive", .derive, window(0, 7, 0, 7, 99), &.{ "TryFromPrimitive", "IntoPrimitive", "FromPrimitive" }),
        entry("tracing-attributes", .attribute, window(0, 1, 20, 1, 99), &.{"instrument"}),
        entry("async-trait", .attribute, window(0, 1, 50, 1, 99), &.{"async_trait"}),
        entry("pin-project-internal", .attribute, window(1, 1, 0, 1, 13), &.{"pin_project"}),
    };

    const packages = blk: {
        @setEvalBranchQuota(20000);
        var pairs: [entries.len]struct { S, usize } = undefined;
        var count: usize = 0;
        for (entries, 0..) |row, i| {
            if (i != 0 and std.mem.eql(u8, entries[i - 1].crate_name, row.crate_name)) continue;
            pairs[count] = .{ row.crate_name, i };
            count += 1;
        }
        break :blk std.StaticStringMapWithEql(usize, samePackage).initComptime(pairs[0..count].*);
    };

    fn first(name: S) ?usize {
        return packages.get(if (samePackage(name, "derive_more-impl")) "derive_more" else name);
    }

    pub fn lookup(name: S, version: S) ?*const PatchEntry {
        const start = first(name) orelse return null;
        for (entries[start..]) |*row| {
            if (!std.mem.eql(u8, row.crate_name, entries[start].crate_name)) break;
            if (row.semver.matches(version)) return row;
        }
        return null;
    }
};

fn samePackage(a: S, b: S) bool {
    if (a.len != b.len) return false;
    for (a, b) |x, y| if (x != y and !((x == '-' and y == '_') or (x == '_' and y == '-'))) return false;
    return true;
}

const derives = blk: {
    @setEvalBranchQuota(50000);
    var count: usize = 0;
    for (PatchRegistry.entries) |row| count += row.exports.len;
    var pairs: [count]struct { S, S } = undefined;
    var len: usize = 0;
    for (PatchRegistry.entries, 0..) |row, i| {
        if (row.kind != .derive and row.kind != .builtin) continue;
        if (PatchRegistry.first(row.crate_name).? != i) continue;
        for (row.exports) |key| {
            // Unqualified Display uses derive_more's renderer.
            if (std.mem.eql(u8, key, "Display") and std.mem.eql(u8, row.crate_name, "strum_macros")) continue;
            pairs[len] = .{ key, row.crate_name };
            len += 1;
        }
    }
    break :blk std.StaticStringMap(S).initComptime(pairs[0..len].*);
};

pub fn crateForDerive(name: S) ?S {
    return derives.get(name);
}

fn allowed(cfg: PatchConfig, name: S) ?usize {
    if (cfg.disable_all) return null;
    const index = PatchRegistry.first(name) orelse return null;
    for (cfg.disabled_crates) |key| if (PatchRegistry.first(key) == index) return null;
    return index;
}

pub fn isPatchEnabled(cfg: PatchConfig, crate_name: S, version: S) bool {
    return allowed(cfg, crate_name) != null and PatchRegistry.lookup(crate_name, version) != null;
}

fn resolved(cfg: PatchConfig, name: S) ?*const PatchEntry {
    const index = allowed(cfg, name) orelse return null;
    for (cfg.versions) |dep| if (PatchRegistry.first(dep.crate_name) == index) return PatchRegistry.lookup(name, dep.version);
    return &PatchRegistry.entries[index];
}

pub fn enabled(cfg: PatchConfig, crate_name: S) bool {
    return resolved(cfg, crate_name) != null;
}

pub fn enabledFor(cfg: PatchConfig, crate_name: S, macro_name: S) bool {
    const row = resolved(cfg, crate_name) orelse return false;
    return row.has(macro_name);
}

test "patch registry stable windows and export narrowing" {
    const expect = std.testing.expect;
    for ([_]S{ "1.0.99", "1.0.300", "1.00.101", "1.0.101-alpha", "1.0.1_25", "1.0.110.0", "1.0.4294967296" }) |bad| try expect(!isPatchEnabled(.{}, "serde_derive", bad));
    for ([_]S{ "1.0.100", "1.0.299" }) |good| try expect(isPatchEnabled(.{}, "serde_derive", good));
    try expect(isPatchEnabled(.{}, "thiserror_impl", "2.0.99"));
    try expect(!enabled(.{ .disabled_crates = &.{"derive_more"} }, "derive_more-impl"));
    const cfg: PatchConfig = .{ .versions = &.{.{ .crate_name = "clap_derive", .version = "4.3.500" }} };
    try expect(enabledFor(cfg, "clap_derive", "ValueEnum"));
    try expect(!enabledFor(cfg, "clap_derive", "Parser"));
    try std.testing.expectEqualStrings("std", crateForDerive("Ord").?);
}
