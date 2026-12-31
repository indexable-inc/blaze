//! A pass alone cannot justify skipping the linker. The program on disk must
//! still match the reads that produced it or the whole lowered module.
//! Keep the receipt outside the package, where a test cannot replace it.
const std = @import("std");
const builtin = @import("builtin");
const executable = @import("../codegen/executable.zig");
const ssa = @import("../ir/ssa/mod.zig");
const add = ssa.digest.add;
const publication = @import("../store/publication.zig");
const work_pool = @import("../fast/work_pool.zig");
const Hash = std.crypto.hash.Blake3;
const BufBlake3 = @import("../codegen/native_store.zig").BufBlake3;
const assert = std.debug.assert;
const heap = std.heap;
const mem = std.mem;
const Key = [32]u8;
const S = []const u8;
const A = std.mem.Allocator;
const Io = std.Io;
const Test = @import("../rust/mono/footprint.zig").Test;
const Details = struct { tests: []const Test, imports: []const []u8 };
const limit = 16 << 20;
const image_size_max: usize = 1 << 30;
const chunk_bytes: usize = 256 << 10;
const fn_chunk: usize = 128;
const name_chunk: usize = 1024;

comptime {
    assert(chunk_bytes > 0);
    assert(fn_chunk > 0);
    assert(name_chunk > 0);
}

fn finish(h: anytype) Key {
    var out: Key = undefined;
    h.final(&out);
    return out;
}

fn chunkCount(len: usize, comptime chunk: usize) usize {
    comptime assert(chunk > 0);
    return len / chunk + @intFromBool(len % chunk != 0);
}

/// Deterministic chunked byte hash whose digest is independent of worker count.
fn addBytesChunked(h: anytype, bytes: S, team: ?*work_pool.WorkPool) void {
    add(h, bytes.len);
    if (bytes.len <= chunk_bytes) {
        h.update(bytes);
        return;
    }
    const n_chunks = chunkCount(bytes.len, chunk_bytes);
    assert(n_chunks > 1);
    const digests = heap.smp_allocator.alloc(Key, n_chunks) catch {
        var off: usize = 0;
        while (off < bytes.len) : (off += chunk_bytes) {
            const end = @min(off + chunk_bytes, bytes.len);
            var ch = Hash.init(.{});
            ch.update(bytes[off..end]);
            var d: Key = undefined;
            ch.final(&d);
            h.update(&d);
        }
        return;
    };
    defer heap.smp_allocator.free(digests);
    const Ctx = struct {
        data: S,
        out: []Key,

        fn run(ctx: *const @This(), i: usize, _: *work_pool.WorkerCtx) void {
            const off = i * chunk_bytes;
            const end = @min(off + chunk_bytes, ctx.data.len);
            var ch = Hash.init(.{});
            ch.update(ctx.data[off..end]);
            ch.final(&ctx.out[i]);
        }
    };
    const ctx: Ctx = .{ .data = bytes, .out = digests };
    if (team) |pool| {
        pool.parallelFor(n_chunks, &ctx, Ctx.run);
    } else {
        for (0..n_chunks) |i| ctx.run(i, undefined);
    }
    h.update(mem.sliceAsBytes(digests));
}

/// Deterministic chunked slice hash whose digest is independent of worker count.
fn addSliceChunked(comptime chunk_len: usize, h: anytype, items: anytype, team: ?*work_pool.WorkPool) void {
    comptime assert(chunk_len > 0);
    add(h, items.len);
    if (items.len <= chunk_len) {
        for (items) |*item| add(h, item.*);
        return;
    }
    const n_chunks = chunkCount(items.len, chunk_len);
    assert(n_chunks > 1);
    const digests = heap.smp_allocator.alloc(Key, n_chunks) catch {
        var off: usize = 0;
        while (off < items.len) : (off += chunk_len) {
            const end = @min(off + chunk_len, items.len);
            var ch: BufBlake3 = .{};
            for (items[off..end]) |*item| add(&ch, item.*);
            var d: Key = undefined;
            ch.final(&d);
            h.update(&d);
        }
        return;
    };
    defer heap.smp_allocator.free(digests);
    const Slice = @TypeOf(items);
    const Ctx = struct {
        slice: Slice,
        out: []Key,

        fn run(ctx: *const @This(), i: usize, _: *work_pool.WorkerCtx) void {
            const off = i * chunk_len;
            const end = @min(off + chunk_len, ctx.slice.len);
            var ch: BufBlake3 = .{};
            for (ctx.slice[off..end]) |*item| add(&ch, item.*);
            ch.final(&ctx.out[i]);
        }
    };
    const ctx: Ctx = .{ .slice = items, .out = digests };
    if (team) |pool| {
        pool.parallelForSteal(n_chunks, &ctx, Ctx.run);
    } else {
        for (0..n_chunks) |i| ctx.run(i, undefined);
    }
    h.update(mem.sliceAsBytes(digests));
}

pub const Output = struct {
    sampler_map: S = "",
    owners: usize = 0,
    file: S,
    name: S,
    goal: @import("../codegen/native_store.zig").Goal = .build,
    receipt: ?S = null,
    key: Key = undefined,
    details: S = "",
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
        return try @import("archives.zig").absent(a, try importsOf(a, m), libraries) == null;
    }

    fn bind(o: *Output, a: A, io: Io, home: S, target: executable.Target, proof: Key) !void {
        var h = Hash.init(.{});
        h.update("blaze.test-image.bind.v3");
        add(&h, .{
            try @import("../store/artifact_cache.zig").compilerId(io),
            target,
            target.features(),
            o.goal,
            o.name,
            proof,
        });
        h.final(&o.key);
        try o.locate(a, home);
    }

    pub fn earlier(o: *Output, a: A, io: Io, home: S, target: executable.Target, proof: Key) !?[]const Test {
        try o.bind(a, io, home, target, proof);
        if (!try o.verify(a, io) or o.details.len == 0) return null;
        const saved = std.json.parseFromSliceLeaky(Details, a, o.details, .{}) catch |err|
            return if (err == error.OutOfMemory) err else null;
        if (builtin.os.tag == .macos and
            target == .aarch64_macos and
            try @import("archives.zig").absent(a, saved.imports, &.{}) != null)
        {
            return null;
        }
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
    ) !void {
        try o.bind(a, io, home, target, proof);
        const data: Details = .{ .tests = tests, .imports = try importsOf(a, m) };
        o.details = try std.json.Stringify.valueAlloc(a, data, .{});
        if (o.details.len > limit - 64) o.receipt = null;
    }

    fn moduleKeyWithTeam(
        o: Output,
        io: Io,
        m: *const ssa.Module,
        names: []const S,
        target: executable.Target,
        entry: u32,
        team: ?*work_pool.WorkPool,
    ) !Key {
        var h: BufBlake3 = .{};
        h.update("blaze.test-image.holds.v3");
        h.update(&try @import("../store/artifact_cache.zig").compilerId(io));
        h.update(&@import("sources").native);
        add(&h, .{ target, target.features(), o.goal, o.name, entry });
        addSliceChunked(name_chunk, &h, names, team);
        // The map is only an index into extern_syms.
        inline for (comptime std.meta.fieldNames(ssa.Module)) |field| {
            if (comptime mem.eql(u8, field, "extern_sym_map")) continue;
            if (comptime mem.eql(u8, field, "functions")) {
                addSliceChunked(fn_chunk, &h, m.functions.items, team);
            } else if (comptime mem.eql(u8, field, "rodata") or mem.eql(u8, field, "globals")) {
                addBytesChunked(&h, @field(m, field).items, team);
            } else {
                add(&h, @field(m, field));
            }
        }
        return finish(&h);
    }

    pub fn holds(
        o: *Output,
        a: A,
        io: Io,
        home: S,
        m: *const ssa.Module,
        names: []const S,
        target: executable.Target,
        entry: u32,
    ) !bool {
        var timer = @import("../accel/platform.zig").Timer.start();
        const wants_pool = m.functions.items.len > fn_chunk or
            m.rodata.items.len > chunk_bytes or
            m.globals.items.len > chunk_bytes or
            names.len > name_chunk;
        const lease = if (wants_pool) work_pool.acquireSharedPool() catch null else null;
        defer if (lease) |owned| owned.release();
        const team = if (lease) |owned| owned.pool else null;
        o.key = try o.moduleKeyWithTeam(io, m, names, target, entry, team);
        timer.lap("native module key");
        defer timer.report("native verify image");
        try o.locate(a, home);
        return o.verifyWithTeam(a, io, team);
    }

    fn locate(o: *Output, a: A, home: S) !void {
        const slot: u8 = @truncate(std.hash.Wyhash.hash(0, o.file));
        o.receipt = try std.fmt.allocPrint(a, "{s}/.blaze/store/test-images-2/{x:0>2}", .{ home, slot });
        o.details = "";
    }

    fn verify(o: *Output, a: A, io: Io) !bool {
        return o.verifyWithTeam(a, io, null);
    }

    fn verifyWithTeam(o: *Output, a: A, io: Io, team: ?*work_pool.WorkPool) !bool {
        const dir = Io.Dir.cwd();
        const row = dir.readFileAlloc(io, o.receipt.?, a, .limited(limit)) catch |err|
            return if (err == error.OutOfMemory) err else false;
        if (row.len < 64 or !mem.eql(u8, &o.key, row[0..32])) return false;
        const stat = dir.statFile(io, o.file, .{}) catch return false;
        if (stat.kind != .file or (builtin.os.tag != .windows and stat.permissions.toMode() & 0o111 == 0)) return false;
        const bytes = dir.readFileAlloc(io, o.file, a, .limited(image_size_max)) catch |err|
            return if (err == error.OutOfMemory) err else false;
        defer a.free(bytes);
        const local_lease = if (team == null and bytes.len > chunk_bytes)
            work_pool.acquireSharedPool() catch null
        else
            null;
        defer if (local_lease) |owned| owned.release();
        const active_team = team orelse if (local_lease) |owned| owned.pool else null;
        if (!mem.eql(u8, &o.sumWithTeam(bytes, row[64..], active_team), row[32..64])) return false;
        o.details = row[64..];
        return true;
    }

    fn sumWithTeam(o: Output, bytes: S, details: S, team: ?*work_pool.WorkPool) Key {
        var h = Hash.init(.{});
        h.update("blaze.test-image.sum.v3");
        h.update(&o.key);
        add(&h, details);
        addBytesChunked(&h, bytes, team);
        return finish(&h);
    }

    fn writeMap(o: Output, a: A, io: Io, image: *const executable.Image, bytes: S) !void {
        const map = try @import("commands.zig").profileMap(a, o.sampler_map, image, bytes, o.owners);
        const path = try mem.concat(a, u8, &.{ o.file, ".sample-map" });
        try publication.write(io, Io.Dir.cwd(), path, &.{map}, .{ .kind = .private });
    }

    pub fn write(o: Output, a: A, io: Io, image: *const executable.Image, entry: u32) !void {
        const bytes = try image.install(a, io, o.file, entry, o.name);
        defer a.free(bytes);
        if (o.sampler_map.len != 0) o.writeMap(a, io, image, bytes) catch {};
        const receipt = o.receipt orelse return;
        const lease = if (bytes.len > chunk_bytes) work_pool.acquireSharedPool() catch null else null;
        defer if (lease) |owned| owned.release();
        const team = if (lease) |owned| owned.pool else null;
        try publication.write(io, Io.Dir.cwd(), receipt, &.{
            &o.key,
            &o.sumWithTeam(bytes, o.details, team),
            o.details,
        }, .{ .kind = .private, .make_path = true });
    }
};

test "rust.mono native test image checks all data, names and published bytes" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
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
    try t.expect(!try out.holds(a, t.io, home, &m, &.{}, target, entry));
    try out.write(a, t.io, &image, entry);
    try t.expect(try out.holds(a, t.io, home, &m, &.{}, target, entry));
    const tests = [_]Test{.{ .path = "one", .key = @splat(0xff), .outside = "clock", .group = 1 }};
    try out.remember(a, t.io, home, target, @splat(3), &tests, &m);
    try out.write(a, t.io, &image, entry);
    try t.expectEqualDeep(@as([]const Test, &tests), (try out.earlier(a, t.io, home, target, @splat(3))).?);
    try t.expect(try out.earlier(a, t.io, home, target, @splat(4)) == null);
    out.goal = .speed;
    try t.expect(try out.earlier(a, t.io, home, target, @splat(3)) == null);
    out.goal = .build;
    // What was not read for one selection is read for every other one, and then for all.
    const part = [_]Test{ tests[0], .{ .path = "two", .key = @splat(0), .outside = "unread", .unread = true } };
    try out.remember(a, t.io, home, target, @splat(3), &part, &m);
    try out.write(a, t.io, &image, entry);
    out.select = .{ .words = &.{"one"}, .exact = true };
    try t.expectEqualDeep(@as([]const Test, &part), (try out.earlier(a, t.io, home, target, @splat(3))).?);
    out.select = .{ .words = &.{"two"}, .exact = true };
    try t.expect(try out.earlier(a, t.io, home, target, @splat(3)) == null);
    try t.expect(out.select == null);
    try t.expect(try out.earlier(a, t.io, home, target, @splat(3)) == null);
    try out.remember(a, t.io, home, target, @splat(3), &tests, &m);
    try out.write(a, t.io, &image, entry);
    try t.expect(!try out.holds(a, t.io, home, &m, &.{}, target, entry));
    try out.write(a, t.io, &image, entry);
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

test "test_image chunked module key and sum are worker-count independent and sensitive to module fields" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    var m: ssa.Module = .{};
    const n_fns = fn_chunk * 2 + 17;
    for (0..n_fns) |i| {
        var f = try ssa.SsaBuilder.init(a, try std.fmt.allocPrint(a, "f_{d}", .{i}), &.{.u64}, .u64);
        defer f.deinit();
        f.switchToBlock(try f.createBlock());
        try f.ret(try f.add(try f.param(0), try f.constU64(i * 13 + 1)));
        _ = try m.addFunction(a, try f.finish());
    }
    const ro_buf = try a.alloc(u8, chunk_bytes + 4096);
    for (ro_buf, 0..) |*b, i| b.* = @truncate(i *% 31 +% 7);
    try m.rodata.appendSlice(a, ro_buf);
    const gl_buf = try a.alloc(u8, chunk_bytes + 1234);
    for (gl_buf, 0..) |*b, i| b.* = @truncate(i *% 17 +% 3);
    try m.globals.appendSlice(a, gl_buf);
    _ = try m.internExternSym(a, "ext_sym_a");
    try m.vtable_entries.append(a, .{ .rodata_offset = 0, .callee = 0 });
    try m.data_pointers.append(a, .{ .at = 0, .target = .{ .function = 1 } });

    const names = try a.alloc(S, name_chunk + 37);
    for (names, 0..) |*slot, i| slot.* = try std.fmt.allocPrint(a, "n_{d}", .{i});

    var out: Output = .{ .file = "program", .name = "program" };
    const target = executable.Target.x86_64_linux;
    const serial_key = try out.moduleKeyWithTeam(t.io, &m, names, target, 0, null);
    for ([_]usize{ 1, 2, 4 }) |workers| {
        const team = try work_pool.WorkPool.init(t.allocator, t.io, workers);
        defer team.deinit();
        const parallel_key = try out.moduleKeyWithTeam(t.io, &m, names, target, 0, team);
        try t.expectEqualSlices(u8, &serial_key, &parallel_key);
    }

    out.key = serial_key;
    const payload = try a.alloc(u8, chunk_bytes * 2 + 511);
    for (payload, 0..) |*b, i| b.* = @truncate(i *% 73 +% 11);
    const serial_sum = out.sumWithTeam(payload, "details", null);
    for ([_]usize{ 1, 2, 4 }) |workers| {
        const team = try work_pool.WorkPool.init(t.allocator, t.io, workers);
        defer team.deinit();
        try t.expectEqualSlices(u8, &serial_sum, &out.sumWithTeam(payload, "details", team));
    }
    payload[chunk_bytes + 7] ^= 1;
    try t.expect(!mem.eql(u8, &serial_sum, &out.sumWithTeam(payload, "details", null)));

    // Mutate fields across chunk boundaries and verify key sensitivity.
    m.functions.items[fn_chunk + 5].insts.items(.lhs)[2] ^= 1;
    try t.expect(!mem.eql(u8, &serial_key, &try out.moduleKeyWithTeam(t.io, &m, names, target, 0, null)));
    m.functions.items[fn_chunk + 5].insts.items(.lhs)[2] ^= 1;

    m.rodata.items[chunk_bytes + 12] ^= 1;
    try t.expect(!mem.eql(u8, &serial_key, &try out.moduleKeyWithTeam(t.io, &m, names, target, 0, null)));
    m.rodata.items[chunk_bytes + 12] ^= 1;

    m.globals.items[chunk_bytes + 9] ^= 1;
    try t.expect(!mem.eql(u8, &serial_key, &try out.moduleKeyWithTeam(t.io, &m, names, target, 0, null)));
    m.globals.items[chunk_bytes + 9] ^= 1;

    m.vtable_entries.items[0].callee = 2;
    try t.expect(!mem.eql(u8, &serial_key, &try out.moduleKeyWithTeam(t.io, &m, names, target, 0, null)));
    m.vtable_entries.items[0].callee = 0;

    m.data_pointers.items[0].target = .{ .function = 2 };
    try t.expect(!mem.eql(u8, &serial_key, &try out.moduleKeyWithTeam(t.io, &m, names, target, 0, null)));
    m.data_pointers.items[0].target = .{ .function = 1 };

    const saved_name = names[name_chunk + 3];
    names[name_chunk + 3] = "changed";
    try t.expect(!mem.eql(u8, &serial_key, &try out.moduleKeyWithTeam(t.io, &m, names, target, 0, null)));
    names[name_chunk + 3] = saved_name;

    m.rodata_alignment = 64;
    try t.expect(!mem.eql(u8, &serial_key, &try out.moduleKeyWithTeam(t.io, &m, names, target, 0, null)));
    m.rodata_alignment = 1;

    m.globals_alignment = 64;
    try t.expect(!mem.eql(u8, &serial_key, &try out.moduleKeyWithTeam(t.io, &m, names, target, 0, null)));
    m.globals_alignment = 1;

    m.personality = 0;
    try t.expect(!mem.eql(u8, &serial_key, &try out.moduleKeyWithTeam(t.io, &m, names, target, 0, null)));
    m.personality = null;

    m.entries = &.{0};
    try t.expect(!mem.eql(u8, &serial_key, &try out.moduleKeyWithTeam(t.io, &m, names, target, 0, null)));
    m.entries = null;

    try m.pieces.append(a, .{ .at = 0, .len = 4, .alignment = 4, .global = false });
    try t.expect(!mem.eql(u8, &serial_key, &try out.moduleKeyWithTeam(t.io, &m, names, target, 0, null)));
    m.pieces.clearRetainingCapacity();

    try m.fixed.append(a, .{ .at = 0, .len = 8 });
    try t.expect(!mem.eql(u8, &serial_key, &try out.moduleKeyWithTeam(t.io, &m, names, target, 0, null)));
    m.fixed.clearRetainingCapacity();

    try m.definitions.append(a, .{ .sym = 0, .at = .{ .global = 0 } });
    try t.expect(!mem.eql(u8, &serial_key, &try out.moduleKeyWithTeam(t.io, &m, names, target, 0, null)));
    m.definitions.clearRetainingCapacity();

    try m.sections.append(a, .{ .name = ".s", .at = 0, .len = 4, .alignment = 4, .global = false });
    try t.expect(!mem.eql(u8, &serial_key, &try out.moduleKeyWithTeam(t.io, &m, names, target, 0, null)));
    m.sections.clearRetainingCapacity();

    m.devirt.world_digest = 42;
    try t.expect(!mem.eql(u8, &serial_key, &try out.moduleKeyWithTeam(t.io, &m, names, target, 0, null)));
    m.devirt.world_digest = 0;

    m.threads.at = 16;
    try t.expect(!mem.eql(u8, &serial_key, &try out.moduleKeyWithTeam(t.io, &m, names, target, 0, null)));
    m.threads.at = 0;

    m.threads.offsets = &.{0};
    try t.expect(!mem.eql(u8, &serial_key, &try out.moduleKeyWithTeam(t.io, &m, names, target, 0, null)));
    m.threads.offsets = &.{};

    m.threads.shapes = &.{.{ .len = 8, .alignment = 8 }};
    try t.expect(!mem.eql(u8, &serial_key, &try out.moduleKeyWithTeam(t.io, &m, names, target, 0, null)));
    m.threads.shapes = &.{};

    m.threads.size = 16;
    try t.expect(!mem.eql(u8, &serial_key, &try out.moduleKeyWithTeam(t.io, &m, names, target, 0, null)));
    m.threads.size = 0;

    m.threads.alignment = 16;
    try t.expect(!mem.eql(u8, &serial_key, &try out.moduleKeyWithTeam(t.io, &m, names, target, 0, null)));
    m.threads.alignment = 8;

    m.word = 4;
    try t.expect(!mem.eql(u8, &serial_key, &try out.moduleKeyWithTeam(t.io, &m, names, target, 0, null)));
    m.word = 8;

    m.exports = &.{.{ .name = "exp", .function = 0, .params = &.{}, .result = .u64 }};
    try t.expect(!mem.eql(u8, &serial_key, &try out.moduleKeyWithTeam(t.io, &m, names, target, 0, null)));
    m.exports = &.{};

    try m.extern_syms.append(a, try a.dupe(u8, "ext_sym_b"));
    try t.expect(!mem.eql(u8, &serial_key, &try out.moduleKeyWithTeam(t.io, &m, names, target, 0, null)));
    _ = m.extern_syms.pop();

    try t.expectEqualSlices(u8, &serial_key, &try out.moduleKeyWithTeam(t.io, &m, names, target, 0, null));
}
