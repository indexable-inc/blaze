//! A pass alone cannot justify skipping the linker. The program on disk must
//! still be the exact output for the whole lowered module, even for --rerun.
//! Keep the receipt outside the package, where a test cannot replace it.
const std = @import("std");
const builtin = @import("builtin");
const executable = @import("../codegen/executable.zig");
const ssa = @import("../ir/ssa/mod.zig");
const add = @import("../ir/ssa/digest.zig").add;
const publication = @import("../store/publication.zig");
const Hash = std.crypto.hash.sha2.Sha256;
const Key = [32]u8;
const S = []const u8;
const A = std.mem.Allocator;
const Io = std.Io;

pub const Output = struct {
    file: S,
    name: S,
    goal: @import("../codegen/native_store.zig").Goal = .build,
    receipt: ?S = null,
    key: Key = undefined,

    pub fn available(a: A, m: *const ssa.Module) !bool {
        var imports: std.ArrayList([]u8) = .empty;
        const defined = try a.alloc(bool, m.extern_syms.items.len);
        @memset(defined, false);
        for (m.definitions.items) |d| defined[d.sym] = true;
        for (m.extern_syms.items, defined) |name, local| if (!local) try imports.append(a, name);
        return try @import("archives.zig").absent(a, imports.items, &.{}) == null;
    }

    pub fn holds(o: *Output, a: A, io: Io, home: S, m: *const ssa.Module, names: []const S, target: executable.Target, entry: u32) !bool {
        var timer = @import("../accel/platform.zig").Timer.start();
        var h = Hash.init(.{});
        h.update(&try @import("../store/artifact_cache.zig").compilerId(io));
        h.update(&@import("sources").native);
        add(&h, .{ target, target.features(), o.goal, o.name, entry, names });
        // The map is only an index into extern_syms.
        inline for (comptime std.meta.fieldNames(ssa.Module)) |field| {
            if (comptime !std.mem.eql(u8, field, "extern_sym_map")) add(&h, @field(m, field));
        }
        h.final(&o.key);
        timer.lap("native module key");
        defer timer.report("native verify image");
        const slot: u8 = @truncate(std.hash.Wyhash.hash(0, o.file));
        o.receipt = try std.fmt.allocPrint(a, "{s}/.blaze/store/test-images-1/{x:0>2}", .{ home, slot });
        var row: [64]u8 = undefined;
        const dir = Io.Dir.cwd();
        const record = dir.readFile(io, o.receipt.?, &row) catch return false;
        if (record.len != row.len or !std.mem.eql(u8, &o.key, row[0..32])) return false;
        const stat = dir.statFile(io, o.file, .{}) catch return false;
        if (stat.kind != .file or (builtin.os.tag != .windows and stat.permissions.toMode() & 0o111 == 0)) return false;
        const bytes = dir.readFileAlloc(io, o.file, a, .limited(1 << 30)) catch |err| return if (err == error.OutOfMemory) err else false;
        defer a.free(bytes);
        return std.mem.eql(u8, &o.sum(bytes), row[32..]);
    }

    fn sum(o: Output, bytes: S) Key {
        var h = Hash.init(.{});
        h.update(&o.key);
        h.update(bytes);
        return h.finalResult();
    }

    pub fn write(o: Output, a: A, io: Io, image: *const executable.Image, entry: u32) !void {
        const bytes = try image.install(a, io, o.file, entry, o.name);
        defer a.free(bytes);
        const receipt = o.receipt orelse return;
        try publication.write(io, Io.Dir.cwd(), receipt, &.{ &o.key, &o.sum(bytes) }, .{ .kind = .private, .make_path = true });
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
    const image: executable.Image = .{ .aarch64_macos = try @import("../codegen/aarch64/module.zig").compileModule(a, &m, .native, target.features()) };
    try t.expect(!try out.holds(a, t.io, home, &m, &.{}, target, entry));
    try out.write(a, t.io, &image, entry);
    try t.expect(try out.holds(a, t.io, home, &m, &.{}, target, entry));
    try t.expect(!try out.holds(a, t.io, home, &m, &.{"renamed"}, target, entry));
    try m.rodata.append(a, 1);
    try t.expect(!try out.holds(a, t.io, home, &m, &.{}, target, entry));
    m.rodata.clearRetainingCapacity();
    try t.expect(try out.holds(a, t.io, home, &m, &.{}, target, entry));
    const file = try tmp.dir.openFile(t.io, "program", .{ .mode = .read_write });
    defer file.close(t.io);
    try file.writePositionalAll(t.io, "torn", 0);
    try t.expect(!try out.holds(a, t.io, home, &m, &.{}, target, entry));
}
