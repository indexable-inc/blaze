//! A pass alone cannot justify skipping the linker. The program on disk must
//! still match the reads that produced it or the whole lowered module.
//! Keep the receipt outside the package, where a test cannot replace it.
const std = @import("std");
const builtin = @import("builtin");
const executable = @import("../codegen/executable.zig");
const ssa = @import("../ir/ssa/mod.zig");
const add = ssa.digest.add;
const publication = @import("../store/publication.zig");
const Witness = @import("files.zig").Witness;
const Hash = std.crypto.hash.sha2.Sha256;
const mem = std.mem;
const Key = [32]u8;
const S = []const u8;
const A = std.mem.Allocator;
const Io = std.Io;
const Test = @import("../rust/mono/footprint.zig").Test;
const archives = @import("archives.zig");
/// `added`: what `archives.unresolved` found for the module.
const Details = struct { tests: []const Test, imports: []const []u8, added: []const archives.Needed };
const limit = 16 << 20;

pub const Output = struct {
    sampler_map: S = "",
    owners: usize = 0,
    file: S,
    name: S,
    goal: @import("../codegen/native_store.zig").Goal = .build,
    receipt: ?S = null,
    key: Key = undefined,
    details: S = "",
    /// `archives.Found.digest`, before `archives.unresolved` adds to it.
    linked: Key = @splat(0),
    /// The tests that are to run, or null for all of them.
    select: ?@import("passed.zig").Filter = null,

    fn importsOf(a: A, m: *const ssa.Module) ![]const []u8 {
        var imports: std.ArrayList([]u8) = .empty;
        const defined = try a.alloc(bool, m.extern_syms.items.len);
        @memset(defined, false);
        for (m.definitions.items) |d| defined[d.sym] = true;
        for (m.extern_syms.items, defined) |name, local| if (!local) try imports.append(a, name);
        return imports.items;
    }

    pub fn available(a: A, m: *const ssa.Module, libraries: []const S) !bool {
        return try archives.absent(a, try importsOf(a, m), libraries) == null;
    }

    fn bind(o: *Output, a: A, io: Io, home: S, target: executable.Target, proof: Key) !void {
        var h = Hash.init(.{});
        add(&h, .{
            try @import("../store/artifact_cache.zig").compilerId(io),
            target,
            target.features(),
            o.goal,
            o.name,
            o.linked,
            proof,
        });
        h.final(&o.key);
        try o.locate(a, home);
    }

    /// `found` is what `linked` is of.
    pub fn earlier(
        o: *Output,
        a: A,
        io: Io,
        home: S,
        target: executable.Target,
        proof: Key,
        found: archives.Found,
        witness: ?*Witness,
    ) !?[]const Test {
        try o.bind(a, io, home, target, proof);
        if (!try o.verify(a, io) or o.details.len == 0) return null;
        const saved = std.json.parseFromSliceLeaky(Details, a, o.details, .{}) catch |err|
            return if (err == error.OutOfMemory) err else null;
        if (builtin.os.tag == .macos and
            target == .aarch64_macos and
            try archives.absent(a, saved.imports, found.libraries.keys()) != null)
        {
            return null;
        }
        if (!try archives.stillThere(a, io, saved.added, found, witness)) return null;
        // A second question about the same program: now all of them are read, so that there is no third.
        for (saved.tests) |t| {
            if (t.unread and (o.select == null or o.select.?.takes(t.path))) {
                o.select = null;
                return null;
            }
        }
        return saved.tests;
    }

    pub fn remember(
        o: *Output,
        a: A,
        io: Io,
        home: S,
        target: executable.Target,
        proof: Key,
        tests: []const Test,
        m: *const ssa.Module,
        added: []const archives.Needed,
    ) !void {
        try o.bind(a, io, home, target, proof);
        const data: Details = .{ .tests = tests, .imports = try importsOf(a, m), .added = added };
        o.details = try std.json.Stringify.valueAlloc(a, data, .{});
        if (o.details.len > limit - 64) o.receipt = null;
    }

    /// `found` is what `archives.unresolved` left. The module has the code of the archives.
    pub fn holds(
        o: *Output,
        a: A,
        io: Io,
        home: S,
        m: *const ssa.Module,
        names: []const S,
        target: executable.Target,
        entry: u32,
        found: archives.Found,
    ) !bool {
        var timer = @import("../accel/platform.zig").Timer.start();
        var h = Hash.init(.{});
        h.update(&try @import("../store/artifact_cache.zig").compilerId(io));
        h.update(&@import("sources").native);
        add(&h, .{
            target, target.features(), o.goal,                 o.name,
            entry,  names,             found.libraries.keys(), found.needed.items,
        });
        // The map is only an index into extern_syms.
        inline for (comptime std.meta.fieldNames(ssa.Module)) |field| {
            if (comptime !mem.eql(u8, field, "extern_sym_map")) add(&h, @field(m, field));
        }
        h.final(&o.key);
        timer.lap("native module key");
        defer timer.report("native verify image");
        try o.locate(a, home);
        return o.verify(a, io);
    }

    fn locate(o: *Output, a: A, home: S) !void {
        const slot: u8 = @truncate(std.hash.Wyhash.hash(0, o.file));
        o.receipt = try std.fmt.allocPrint(a, "{s}/.blaze/store/test-images-2/{x:0>2}", .{ home, slot });
        o.details = "";
    }

    fn verify(o: *Output, a: A, io: Io) !bool {
        const dir = Io.Dir.cwd();
        const row = dir.readFileAlloc(io, o.receipt.?, a, .limited(limit)) catch |err|
            return if (err == error.OutOfMemory) err else false;
        if (row.len < 64 or !mem.eql(u8, &o.key, row[0..32])) return false;
        const stat = dir.statFile(io, o.file, .{}) catch return false;
        if (stat.kind != .file or (builtin.os.tag != .windows and stat.permissions.toMode() & 0o111 == 0)) return false;
        const bytes = dir.readFileAlloc(io, o.file, a, .limited(1 << 30)) catch |err|
            return if (err == error.OutOfMemory) err else false;
        defer a.free(bytes);
        if (!mem.eql(u8, &o.sum(bytes, row[64..]), row[32..64])) return false;
        o.details = row[64..];
        return true;
    }

    fn sum(o: Output, bytes: S, details: S) Key {
        var h = Hash.init(.{});
        h.update(&o.key);
        add(&h, details);
        h.update(bytes);
        return h.finalResult();
    }

    fn writeMap(o: Output, a: A, io: Io, image: *const executable.Image, bytes: S) !void {
        const map = try @import("commands.zig").machMap(a, o.sampler_map, image, bytes, o.owners);
        const path = try mem.concat(a, u8, &.{ o.file, ".sample-map" });
        try publication.write(io, Io.Dir.cwd(), path, &.{map}, .{ .kind = .private });
    }

    pub fn write(o: Output, a: A, io: Io, image: *const executable.Image, entry: u32) !void {
        const bytes = try image.install(a, io, o.file, entry, o.name);
        defer a.free(bytes);
        if (o.sampler_map.len != 0) o.writeMap(a, io, image, bytes) catch {};
        const receipt = o.receipt orelse return;
        try publication.write(io, Io.Dir.cwd(), receipt, &.{
            &o.key,
            &o.sum(bytes, o.details),
            o.details,
        }, .{ .kind = .private, .make_path = true });
    }
};

test "rust.mono native test image checks all data, names and published bytes" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const home = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    var out: Output = .{ .file = try std.fs.path.join(a, &.{ home, "program" }), .name = "program" };
    var m: ssa.Module = .{};
    var f = try ssa.SsaBuilder.init(a, "", &.{}, .u64);
    defer f.deinit();
    f.switchToBlock(try f.createBlock());
    try f.ret(try f.constU64(0));
    const entry = try m.addFunction(a, try f.finish());
    const target = executable.Target.aarch64_macos;
    const image: executable.Image = .{ .aarch64_macos = try @import("../codegen/aarch64/module.zig").compileModule(
        a,
        &m,
        .native,
        target.features(),
    ) };
    var libraries: std.StringArrayHashMapUnmanaged(void) = .empty;
    var needed: std.ArrayList(archives.Needed) = .empty;
    var found: archives.Found = .{
        .archives = &.{},
        .libraries = &libraries,
        .crates = &.{},
        .needed = &needed,
        .dirs = &.{},
    };
    out.linked = found.digest();
    try t.expect(!try out.holds(a, t.io, home, &m, &.{}, target, entry, found));
    try out.write(a, t.io, &image, entry);
    try t.expect(try out.holds(a, t.io, home, &m, &.{}, target, entry, found));
    const tests = [_]Test{.{ .path = "one", .key = @splat(0xff), .outside = "clock", .group = 1 }};
    try out.remember(a, t.io, home, target, @splat(3), &tests, &m, &.{});
    try out.write(a, t.io, &image, entry);
    try t.expectEqualDeep(
        @as([]const Test, &tests),
        (try out.earlier(a, t.io, home, target, @splat(3), found, null)).?,
    );
    try t.expect(try out.earlier(a, t.io, home, target, @splat(4), found, null) == null);
    out.goal = .speed;
    try t.expect(try out.earlier(a, t.io, home, target, @splat(3), found, null) == null);
    out.goal = .build;
    // Another archive, or a library that a name in the module finds elsewhere now.
    found.archives = &.{.{ .name = "x", .bytes = "one", .whole = false }};
    out.linked = found.digest();
    try t.expect(try out.earlier(a, t.io, home, target, @splat(3), found, null) == null);
    found.archives = &.{};
    out.linked = found.digest();
    try t.expect(try out.earlier(a, t.io, home, target, @splat(3), found, null) != null);
    try out.remember(
        a,
        t.io,
        home,
        target,
        @splat(3),
        &tests,
        &m,
        &.{.{ .name = "nowhere", .soname = "libnowhere.so" }},
    );
    try out.write(a, t.io, &image, entry);
    try t.expect(try out.earlier(a, t.io, home, target, @splat(3), found, null) == null);
    // What was not read for one selection is read for every other one, and then for all.
    const part = [_]Test{ tests[0], .{ .path = "two", .key = @splat(0), .outside = "unread", .unread = true } };
    try out.remember(a, t.io, home, target, @splat(3), &part, &m, &.{});
    try out.write(a, t.io, &image, entry);
    out.select = .{ .words = &.{"one"}, .exact = true };
    try t.expectEqualDeep(@as([]const Test, &part), (try out.earlier(a, t.io, home, target, @splat(3), found, null)).?);
    out.select = .{ .words = &.{"two"}, .exact = true };
    try t.expect(try out.earlier(a, t.io, home, target, @splat(3), found, null) == null);
    try t.expect(out.select == null);
    try t.expect(try out.earlier(a, t.io, home, target, @splat(3), found, null) == null);
    try out.remember(a, t.io, home, target, @splat(3), &tests, &m, &.{});
    try out.write(a, t.io, &image, entry);
    try t.expect(!try out.holds(a, t.io, home, &m, &.{}, target, entry, found));
    try out.write(a, t.io, &image, entry);
    try t.expect(!try out.holds(a, t.io, home, &m, &.{"renamed"}, target, entry, found));
    try m.rodata.append(a, 1);
    try t.expect(!try out.holds(a, t.io, home, &m, &.{}, target, entry, found));
    m.rodata.clearRetainingCapacity();
    try libraries.put(a, "libx.so", {});
    try t.expect(!try out.holds(a, t.io, home, &m, &.{}, target, entry, found));
    libraries.clearRetainingCapacity();
    try t.expect(try out.holds(a, t.io, home, &m, &.{}, target, entry, found));
    const file = try tmp.dir.openFile(t.io, "program", .{ .mode = .read_write });
    defer file.close(t.io);
    try file.writePositionalAll(t.io, "torn", 0);
    try t.expect(!try out.holds(a, t.io, home, &m, &.{}, target, entry, found));
}
