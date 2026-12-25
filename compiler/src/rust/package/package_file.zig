//! The package.bl schema: what the source of one package cannot say, or where a program lies that is kept elsewhere.
const std = @import("std");
const Reader = @import("literal.zig");
const S = []const u8;
const A = std.mem.Allocator;
const mem = std.mem;

pub const Package = struct {
    limit: @import("../effect.zig").PackageLimit = .{},
    /// A pin to a program elsewhere. Null for a package with its source in this folder.
    source: ?S = null,
    bin: ?S = null,
    summary: ?S = null,
    /// Only for code that has not moved to what the ending of its files says.
    features: []const Feature = &.{},
    /// Features that each build turns on.
    default: []const S = &.{},
    /// Features that a build of tests turns on too, also where the tests are of a package that uses this one.
    @"test": []const S = &.{},
    /// Where its tests write in the project beside their own folders: `test_writes.zig`.
    test_writes: []const S = &.{},
    /// For a package that starts programs: its trait of grants and the type of its context, for `blaze call`.
    call_grant: ?S = null,
    call_context: ?S = null,
};

/// `values` are what it turns on: a feature of this package, or `package/feature`.
pub const Feature = struct { name: S, values: []const S };

pub fn parse(a: A, bytes: S, why: ?*S) !Package {
    var r = try Reader.start(a, bytes, why);
    const Field = std.meta.FieldEnum(Package);
    var seen = std.EnumArray(Field, bool).initFill(false);
    var out: Package = .{};
    while (r.field(Field, &seen) catch |err| {
        if (err == error.UnknownField) {
            if (why) |text| {
                if (mem.startsWith(u8, text.*, "unknown field 'edition'")) {
                    text.* =
                        "a package has no edition: there is one Blaze. `older` in project.bl lists the packages that are not moved to it yet";
                }
            }
        }
        return err;
    }) |field| {
        switch (field) {
            .limit => {
                const effect = @import("../effect.zig");
                const offset = r.lexed.tokens.items(.start)[r.i - 2];
                out.limit.line = @intCast(1 + mem.countScalar(u8, bytes[0..offset], '\n'));
                if (!r.take(.l_bracket)) return error.GapEffectArguments;
                while (!r.take(.r_bracket)) {
                    const word = r.name() orelse return error.UnknownEffect;
                    try effect.addWord(&out.limit.bits, word);
                    if (r.tag() != .r_bracket and !r.take(.comma)) return error.ExpectedComma;
                }
            },
            .source => out.source = try r.string(),
            .bin => out.bin = try r.string(),
            .summary => out.summary = try r.string(),
            .features => out.features = try features(&r),
            .default => out.default = try r.strings(),
            .@"test" => out.@"test" = try r.strings(),
            .test_writes => out.test_writes = try r.strings(),
            .call_grant => out.call_grant = try r.string(),
            .call_context => out.call_context = try r.string(),
        }
        try r.comma();
    }
    if (out.bin) |bin| if (bin.len == 0) return error.InvalidBin;
    try r.finish();
    if (mem.findScalar(bool, &seen.values, true) == null) {
        if (why) |text| text.* = "it says nothing: delete the file";
        return error.EmptyPackage;
    }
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
    try r.open();
    var out: std.StringArrayHashMapUnmanaged(Feature) = .empty;
    while (!r.take(.r_paren)) {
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
    const limits = try parse(a, "\n limit: [panic, alloc, block]", null);
    try t.expectEqual(effect.bit(.panic) | effect.bit(.alloc) | effect.bit(.block), limits.limit.bits);
    try t.expectEqual(2, limits.limit.line);
    try t.expectError(error.DuplicateEffect, parse(a, "limit: [io, io]", null));
    try t.expectError(error.UnknownEffect, parse(a, "limit: [other]", null));
    var why: S = "";
    const p = try parse(a,
        \\features: (std: [], "h-3": ["std", "quic/fast"]), default: ["std"], test: ["h-3"]
    , &why);
    try t.expect(p.source == null);
    try t.expectEqualStrings("h-3", p.features[1].name);
    try t.expectEqualStrings("quic/fast", p.features[1].values[1]);
    try t.expectEqualStrings("std", p.default[0]);
    try t.expectEqualStrings("h-3", p.@"test"[0]);
    try t.expectError(error.UnknownField, parse(a, "name: \"x\"", &why));
    try t.expect(mem.find(u8, why, "summary") != null);
    try t.expectError(error.UnknownField, parse(a, "edition: \"2024\"", &why));
    try t.expect(mem.startsWith(u8, why, "a package has no edition"));
    try t.expectError(error.DuplicateField, parse(a, "features: (a: [], a: [])", &why));
    try t.expectError(error.EmptyPackage, parse(a, "// Nothing.", &why));
    try t.expectError(error.ExpectedRecord, parse(a, "Package { default: [] }", &why));
    try t.expectEqualStrings(
        "write only the fields, as in a call: name: \"value\", with no type and no bracket around them",
        why,
    );
    try t.expectError(error.ExpectedRecord, parse(a, "{ default: [] }", &why));
    try t.expectError(error.ExpectedRecord, parse(a, "features: { a: [] }", &why));
    try t.expectEqualStrings("write a record in ( ): { } holds code", why);
    try t.expectError(error.ExpectedEndOfFile, parse(a, "default: [], ..", &why));
    try t.expect(mem.startsWith(u8, why, "remove `..`"));
}
