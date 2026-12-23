//! The package.bl schema: what the source of one package cannot say, or where a program lies that is kept elsewhere.
const std = @import("std");
const Reader = @import("literal.zig");
const S = []const u8;
const A = std.mem.Allocator;

pub const Package = struct {
    limit: @import("../effect.zig").PackageLimit = .{},
    /// A pin to a program elsewhere. Null for a package with its source in this folder.
    source: ?S = null,
    bin: ?S = null,
    summary: ?S = null,
    /// Where the extension of the source files does not say it.
    edition: ?S = null,
    features: []const Feature = &.{},
    /// Features that each build turns on.
    default: []const S = &.{},
    /// Features that a build of tests turns on too, also where the tests are of a package that uses this one.
    @"test": []const S = &.{},
};

/// `values` are what it turns on: a feature of this package, or `package/feature`.
pub const Feature = struct { name: S, values: []const S };

pub fn parse(a: A, bytes: S, why: ?*S) !Package {
    var r = try Reader.start(a, bytes, "Package", error.ExpectedPackage);
    const Field = std.meta.FieldEnum(Package);
    var seen = std.EnumArray(Field, bool).initFill(false);
    var out: Package = .{};
    while (try r.field(Field, &seen, why)) |field| {
        switch (field) {
            .limit => {
                const effect = @import("../effect.zig");
                const offset = r.lexed.tokens.items(.start)[r.i - 2];
                out.limit.line = @intCast(1 + std.mem.countScalar(u8, bytes[0..offset], '\n'));
                if (!r.take(.l_bracket)) return error.GapEffectArguments;
                while (!r.take(.r_bracket)) {
                    const word = r.name() orelse return error.UnknownEffect;
                    const e = std.meta.stringToEnum(effect.Effect, word) orelse return error.UnknownEffect;
                    if (out.limit.bits & effect.bit(e) != 0) return error.DuplicateEffect;
                    out.limit.bits |= effect.bit(e);
                    if (r.tag() != .r_bracket and !r.take(.comma)) return error.ExpectedComma;
                }
            },
            .source => out.source = try r.string(),
            .bin => out.bin = try r.string(),
            .summary => out.summary = try r.string(),
            .edition => out.edition = try r.string(),
            .features => out.features = try features(&r),
            .default => out.default = try r.strings(),
            .@"test" => out.@"test" = try r.strings(),
        }
        try r.comma();
    }
    if (out.bin) |bin| if (bin.len == 0) return error.InvalidBin;
    const all = for (std.enums.values(Field)) |field| {
        if (!seen.get(field)) break false;
    } else true;
    try r.finish(!all, error.ExpectedEndOfPackage);
    return out;
}

/// Null without the file.
pub fn read(a: A, io: std.Io, dir: S, why: *S) !?Package {
    const name = try std.fs.path.join(a, &.{ dir, "package.bl" });
    const bytes = std.Io.Dir.cwd().readFileAlloc(io, name, a, .limited(64 << 10)) catch |err| {
        if (err == error.FileNotFound) return null;
        return err;
    };
    var package = parse(a, bytes, why) catch |err| {
        why.* = try std.fmt.allocPrint(a, "{s}: {s}", .{ name, if (why.len != 0) why.* else @errorName(err) });
        return err;
    };
    if (package.limit.bits != 0) package.limit.file = name;
    return package;
}

fn features(r: *Reader) ![]const Feature {
    if (!r.take(.l_brace)) return error.ExpectedTable;
    var out: std.StringArrayHashMapUnmanaged(Feature) = .empty;
    while (!r.take(.r_brace)) {
        const name = try r.key();
        const slot = try out.getOrPut(r.a, name);
        if (slot.found_existing) return error.DuplicateField;
        slot.value_ptr.* = .{ .name = name, .values = try r.strings() };
        try r.comma();
    }
    return out.values();
}

test "package.bl holds a pin or the facts of a source package" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const effect = @import("../effect.zig");
    const limits = try parse(a, "Package {\n limit: [panic, alloc, block], .. }", null);
    try t.expectEqual(effect.bit(.panic) | effect.bit(.alloc) | effect.bit(.block), limits.limit.bits);
    try t.expectEqual(2, limits.limit.line);
    try t.expectError(error.DuplicateEffect, parse(a, "Package { limit: [io, io], .. }", null));
    try t.expectError(error.UnknownEffect, parse(a, "Package { limit: [other], .. }", null));
    var why: S = "";
    const p = try parse(a,
        \\Package { edition: "blaze-2026.11", features: { std: [], "h-3": ["std", "quic/fast"] }, default: ["std"], test: ["h-3"], .. }
    , &why);
    try t.expect(p.source == null);
    try t.expectEqualStrings("blaze-2026.11", p.edition.?);
    try t.expectEqualStrings("h-3", p.features[1].name);
    try t.expectEqualStrings("quic/fast", p.features[1].values[1]);
    try t.expectEqualStrings("std", p.default[0]);
    try t.expectEqualStrings("h-3", p.@"test"[0]);
    try t.expectError(error.UnknownField, parse(a, "Package { name: \"x\", .. }", &why));
    try t.expect(std.mem.find(u8, why, "edition") != null);
    try t.expectError(error.DuplicateField, parse(a, "Package { features: { a: [], a: [] }, .. }", &why));
    try t.expectError(error.ExpectedDefaults, parse(a, "Package { default: [] }", &why));
}
