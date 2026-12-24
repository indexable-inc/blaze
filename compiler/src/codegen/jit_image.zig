//! Relocatable ARM64 images and individual functions before JIT installation.
//! The caller owns a scratch arena. decode and decodeFn own copies. readMappedFn borrows aligned words.
const std = @import("std");
const dense = @import("../store/dense.zig");
const types = @import("aarch64/types.zig");
const DataPointer = @import("common.zig").DataPointer;
const ssa = @import("../ir/ssa/mod.zig");
const Allocator = std.mem.Allocator;
const magic = "BZJIT04";
pub const FnSummary = @import("fn_summary.zig").FnSummary;
const native_tag = target_tag;

pub const Image = struct {
    compiled: types.CompiledModule,
    main: u32,
    kind: enum { scalar, void_ret, sret, result },
    size: usize,
    opt_tier: u8 = 0,
    target_tag: []const u8 = native_tag,
    summaries: []const FnSummary = &.{},
};

pub const FnEntry = struct {
    compiled_key: [32]u8,
    summary: FnSummary,
    words: []const u32,
    frame_size: u32 = 0,
    extern_syms: []const []const u8 = &.{},
    extern_patches: []const types.ExternPatch = &.{},
    global_patches: []const types.GlobalPatch = &.{},
    calls: []const types.CallPatch = &.{},
    pointers: []const types.FnAddrPatch = &.{},
    constants: []const types.RodataPatch = &.{},
    opt_tier: u8 = 1,
    target_tag: []const u8 = native_tag,
};

pub fn put(w: *std.Io.Writer, value: usize) !void {
    var b: [4]u8 = undefined;
    std.mem.writeInt(u32, &b, std.math.cast(u32, value) orelse return error.ImageTooLarge, .little);
    try w.writeAll(&b);
}

pub fn get(r: *std.Io.Reader) !u32 {
    return std.mem.readInt(u32, (try r.take(4))[0..4], .little);
}

fn writeSlice(w: *std.Io.Writer, items: anytype) !void {
    try put(w, items.len);
    try w.writeAll(dense.bytes(items));
}

fn readSlice(comptime T: type, a: Allocator, r: *std.Io.Reader) ![]T {
    const n: usize = try get(r);
    if (n > r.bufferedLen() / @sizeOf(T)) return error.Corrupt;
    const items = try a.alloc(T, n);
    @memcpy(std.mem.sliceAsBytes(items), try r.take(n * @sizeOf(T)));
    return items;
}

fn writePatches(w: *std.Io.Writer, patches: anytype, comptime field: []const u8) !void {
    try put(w, patches.len);
    for (patches) |p| {
        if (@hasField(@TypeOf(p), "part")) if (p.part != .site) return error.UnsupportedOp;
        try put(w, p.word_idx);
        if (comptime @TypeOf(p) == types.GlobalPatch) try writeTarget(w, p.target) else try put(w, @field(p, field));
        if (@hasField(@TypeOf(p), "rd")) try put(w, p.rd);
    }
}

/// Which case of the union, then its number.
fn writeTarget(w: *std.Io.Writer, target: anytype) !void {
    try put(w, @backingInt(std.meta.activeTag(target)));
    switch (target) {
        inline else => |value| if (@TypeOf(value) == ssa.ImportAddress) {
            try put(w, value.sym);
            try put(w, @as(u32, @bitCast(value.distance)));
        } else try put(w, value),
    }
}
fn readTarget(comptime T: type, r: *std.Io.Reader) !T {
    const tag = try get(r);
    const value = try get(r);
    return switch (std.enums.fromInt(std.meta.Tag(T), tag) orelse return error.Corrupt) {
        inline else => |t| @unionInit(T, @tagName(t), if (@FieldType(T, @tagName(t)) == ssa.ImportAddress) .{ .sym = value, .distance = @bitCast(try get(r)) } else value),
    };
}

fn readPatches(comptime T: type, a: Allocator, r: *std.Io.Reader, words: usize, limit: usize, comptime field: []const u8, comptime width: usize) ![]T {
    const n = try get(r);
    if (n > r.bufferedLen() / (if (T == types.GlobalPatch) @as(usize, 16) else if (@hasField(T, "rd")) 12 else 8)) return error.Corrupt;
    const items = try a.alloc(T, n);
    for (items) |*p| {
        // The writer refuses any other.
        if (@hasField(T, "part")) p.part = .site;
        if (@hasField(T, "offset")) p.offset = 0;
        // The image is machine code alone, so a call in it has no instruction to be bound again by.
        if (@hasField(T, "site")) p.site = ssa.NONE;
        p.word_idx = try get(r);
        if (p.word_idx > words or words - p.word_idx < width) return error.Corrupt;
        if (comptime T == types.GlobalPatch) {
            p.target = try readTarget(@TypeOf(p.target), r);
            if (words - p.word_idx < p.words()) return error.Corrupt;
        } else {
            @field(p, field) = try get(r);
            if (@field(p, field) >= limit) return error.Corrupt;
        }
        if (@hasField(T, "rd")) p.rd = std.math.cast(u5, try get(r)) orelse return error.Corrupt;
    }
    return items;
}

pub fn encode(a: Allocator, image: Image) ![]const u8 {
    return writeRecord(a, image);
}
pub fn encodeFn(a: Allocator, entry: FnEntry) ![]const u8 {
    return writeRecord(a, entry);
}

fn writeRecord(a: Allocator, value: anytype) ![]const u8 {
    var buf = std.Io.Writer.Allocating.init(a);
    errdefer buf.deinit();
    try writeBody(&buf.writer, value);
    return buf.toOwnedSlice();
}

/// Stream the identical BZJIT04 record directly into a surrounding pack.
pub fn writeFn(w: *std.Io.Writer, entry: FnEntry) !void {
    try writeBody(w, entry);
}

/// The globals before any address is in them: `JitArena.load` fills in the addresses of its own mapping,
/// and only then makes the block of each thread from the last bytes.
fn writeData(w: *std.Io.Writer, m: types.CompiledModule) !void {
    if (ssa.Section.needLoader(m.sections)) return error.NeedsLoader;
    try writeSlice(w, m.globals);
    try put(w, m.globals_alignment);
    try put(w, m.data_pointers.len);
    for (m.data_pointers) |p| {
        try put(w, p.at);
        try writeTarget(w, p.target);
    }
    try writeSlice(w, m.threads.offsets);
    if (m.threads.offsets.len != 0) for ([_]u32{ m.threads.at, m.threads.size, m.threads.alignment }) |value| try put(w, value);
}

fn readData(a: Allocator, r: *std.Io.Reader, m: *types.CompiledModule) !void {
    m.globals = try readSlice(u8, a, r);
    m.globals_alignment = try get(r);
    if (!ssa.Module.validGlobalAlignment(m.globals_alignment)) return error.Corrupt;
    const count = try get(r);
    if (count > r.bufferedLen() / 12) return error.Corrupt;
    const pointers = try a.alloc(DataPointer, count);
    m.data_pointers = pointers;
    for (pointers) |*p| {
        p.at = try get(r);
        p.target = try readTarget(@TypeOf(p.target), r);
        const limit, const offset = switch (p.target) {
            .image => |offset| .{ m.words.items.len * 4, offset },
            .global => |offset| .{ m.globals.len, offset },
            // The names come later, and are checked there.
            .external => |to| .{ std.math.maxInt(u32), to.sym },
        };
        if (@as(u64, p.at) + 8 > m.globals.len or offset > limit) return error.Corrupt;
    }
    const offsets = try readSlice(u32, a, r);
    if (offsets.len == 0) return;
    m.threads = .{ .offsets = offsets, .at = try get(r), .size = try get(r), .alignment = try get(r) };
    _ = m.threads.template(m.globals.len) catch return error.Corrupt;
    for (offsets) |offset| if (offset > m.threads.size) return error.Corrupt;
}

fn writeBody(w: *std.Io.Writer, value: anytype) !void {
    const single = @TypeOf(value) == FnEntry;
    try w.writeAll(magic);
    try w.writeAll(&.{ @intFromBool(single), value.opt_tier });
    try writeSlice(w, value.target_tag);
    if (single) {
        try w.writeAll(&value.compiled_key);
        try w.writeAll(dense.one(&value.summary));
        try put(w, value.frame_size);
        try writeSlice(w, value.words);
        try writePatches(w, value.calls, "callee");
        try writePatches(w, value.pointers, "target_fn");
        try writePatches(w, value.constants, "rodata_offset");
    } else {
        const m = value.compiled;
        // The entry has no place for the tables, and a loader must know of the pads.
        if (m.unwind.pads) return error.NoUnwindTables;
        try put(w, value.main);
        try put(w, @backingInt(value.kind));
        try put(w, value.size);
        try put(w, m.code_words);
        try writeSlice(w, value.summaries);
        try writeSlice(w, m.words.items);
        try writeSlice(w, m.fn_byte_offsets.items);
        try writeSlice(w, m.fn_frame_sizes.items);
        try writeData(w, m);
    }
    const syms = if (single) value.extern_syms else value.compiled.extern_syms.items;
    try put(w, syms.len);
    for (syms) |sym| try writeSlice(w, sym);
    try writePatches(w, if (single) value.global_patches else value.compiled.global_patches.items, "target");
    try writePatches(w, if (single) value.extern_patches else value.compiled.extern_patches.items, "sym_id");
}

pub fn decode(a: Allocator, bytes: []const u8) !Image {
    return readRecord(Image, a, bytes);
}
pub fn decodeFn(a: Allocator, bytes: []const u8) !FnEntry {
    return readRecord(FnEntry, a, bytes);
}

fn readRecord(comptime T: type, a: Allocator, bytes: []const u8) !T {
    var reader = std.Io.Reader.fixed(bytes);
    const result = try readBody(T, a, &reader, false);
    if (reader.bufferedLen() != 0) return error.Corrupt;
    return result;
}

/// Consumes one self-delimiting record from a fixed mapping.
pub fn readMappedFn(a: Allocator, r: *std.Io.Reader) !FnEntry {
    return readBody(FnEntry, a, r, true);
}

pub fn wordOffset(tag: []const u8) usize {
    return magic.len + 2 + 4 + tag.len + 32 + @sizeOf(FnSummary) + 4 + 4;
}

fn readBody(comptime T: type, a: Allocator, r: *std.Io.Reader, comptime mapped: bool) !T {
    const single = T == FnEntry;
    if (!std.mem.eql(u8, try r.take(magic.len), magic) or try r.takeByte() != @intFromBool(single)) return error.Corrupt;
    var out: T = undefined;
    out.opt_tier = try r.takeByte();
    if (out.opt_tier > 2) return error.Corrupt;
    out.target_tag = if (mapped) try r.take(try get(r)) else try readSlice(u8, a, r);
    const unlimited = std.math.maxInt(usize);
    if (single) {
        @memcpy(&out.compiled_key, try r.take(32));
        @memcpy(std.mem.asBytes(&out.summary), try r.take(@sizeOf(FnSummary)));
        out.frame_size = try get(r);
        out.words = if (mapped) blk: {
            const n = try get(r);
            if (n > r.bufferedLen() / 4) return error.Corrupt;
            const raw = try r.take(@as(usize, n) * 4);
            if (@intFromPtr(raw.ptr) % 4 != 0) return error.Corrupt;
            break :blk std.mem.bytesAsSlice(u32, @as([]align(4) const u8, @alignCast(raw)));
        } else try readSlice(u32, a, r);
        if (out.words.len == 0) return error.Corrupt;
        out.calls = try readPatches(types.CallPatch, a, r, out.words.len, unlimited, "callee", 1);
        out.pointers = try readPatches(types.FnAddrPatch, a, r, out.words.len, unlimited, "target_fn", 2);
        out.constants = try readPatches(types.RodataPatch, a, r, out.words.len, unlimited, "rodata_offset", 2);
    } else {
        out.main = try get(r);
        out.kind = switch (try get(r)) {
            0 => .scalar,
            1 => .void_ret,
            2 => .sret,
            3 => .result,
            else => return error.Corrupt,
        };
        out.size = try get(r);
        const m = &out.compiled;
        m.* = .{};
        m.code_words = try get(r);
        out.summaries = try readSlice(FnSummary, a, r);
        m.words = .fromOwnedSlice(try readSlice(u32, a, r));
        m.fn_byte_offsets = .fromOwnedSlice(try readSlice(u32, a, r));
        m.fn_frame_sizes = .fromOwnedSlice(try readSlice(u32, a, r));
        const offsets = m.fn_byte_offsets.items;
        if (m.code_words > m.words.items.len or out.main >= offsets.len or offsets.len != m.fn_frame_sizes.items.len or offsets[out.main] / 4 >= m.code_words or (out.summaries.len != 0 and out.summaries.len != offsets.len)) return error.Corrupt;
        for (offsets) |off| if (off % 4 != 0 or off / 4 > m.code_words) return error.Corrupt;
        try readData(a, r, m);
    }
    const symbols = try get(r);
    if (symbols > r.bufferedLen() / 4) return error.Corrupt;
    const names = try a.alloc([]u8, symbols);
    for (names) |*name| name.* = try readSlice(u8, a, r);
    const count = if (single) out.words.len else out.compiled.code_words;
    const globals = try readPatches(types.GlobalPatch, a, r, count, unlimited, "target", 2);
    const externs = try readPatches(types.ExternPatch, a, r, count, symbols, "sym_id", 2);
    if (single) {
        out.extern_syms = names;
        out.global_patches = globals;
        out.extern_patches = externs;
    } else {
        for (globals) |p| switch (p.target) {
            .global => {},
            .thread => |number| _ = out.compiled.threads.offset(number) catch return error.Corrupt,
        };
        for (out.compiled.data_pointers) |p| if (p.target == .external and p.target.external.sym >= symbols) return error.Corrupt;
        out.compiled.extern_syms = .fromOwnedSlice(names);
        out.compiled.global_patches = .fromOwnedSlice(globals);
        out.compiled.extern_patches = .fromOwnedSlice(externs);
    }

    return out;
}
// DISK
const host = @import("builtin");
pub const target_tag = "aarch64-" ++ @tagName(host.os.tag) ++ "-" ++ @tagName(host.abi) ++ "/" ++ magic ++ "/" ++ @import("sources").version;

pub fn openDir(io: std.Io, home: []const u8) !std.Io.Dir {
    const parent = try std.Io.Dir.openDirAbsolute(io, home, .{});
    defer parent.close(io);
    return parent.createDirPathOpen(io, ".blaze/store/jit", .{});
}

pub fn openStoreDir(io: std.Io, root: []const u8) !std.Io.Dir {
    const parent = try std.Io.Dir.cwd().createDirPathOpen(io, root, .{});
    defer parent.close(io);
    return parent.createDirPathOpen(io, "jit", .{});
}

/// Borrowed jit directory. The short filename is only a locator. Verify the
/// full key and payload together before decoding any executable bytes.
pub const Store = struct {
    io: std.Io,
    dir: std.Io.Dir,

    fn digest(key: [32]u8, bytes: []const u8) [32]u8 {
        var h = std.crypto.hash.Blake3.init(.{});
        h.update(&key);
        h.update(bytes);
        var hash: [32]u8 = undefined;
        h.final(&hash);
        return hash;
    }

    pub fn save(self: Store, path: []const u8, key: [32]u8, bytes: []const u8) !void {
        try @import("../store/publication.zig").write(self.io, self.dir, path, &.{ bytes, &key, &digest(key, bytes) }, .{});
    }

    fn load(self: Store, a: Allocator, path: []const u8, key: [32]u8) !?[]const u8 {
        const raw = self.dir.readFileAlloc(self.io, path, a, .limited(512 << 20)) catch |err| switch (err) {
            error.FileNotFound => return null,
            else => return err,
        };
        return verify(raw, key) catch |err| switch (err) {
            error.KeyMismatch => return null,
            error.Corrupt => return error.Corrupt,
        };
    }

    /// A short function filename can collide. A dependency pack uses
    /// the entire key, so its caller treats a mismatch as corruption.
    pub fn verify(raw: []const u8, key: [32]u8) error{ Corrupt, KeyMismatch }![]const u8 {
        if (raw.len < 64) return error.Corrupt;
        const bytes = raw[0 .. raw.len - 64];
        const trailer = raw[bytes.len..];
        if (!std.mem.eql(u8, trailer[0..32], &key)) return error.KeyMismatch;
        if (!std.mem.eql(u8, trailer[32..], &digest(key, bytes))) return error.Corrupt;
        return bytes;
    }

    fn fnPath(key: [32]u8) [24]u8 {
        return "fn/".* ++ std.fmt.bytesToHex(key[0..8].*, .lower) ++ ".bzfn".*;
    }
    pub fn saveFn(self: Store, a: Allocator, entry: FnEntry) !void {
        try self.dir.createDirPath(self.io, "fn");
        try self.save(&fnPath(entry.compiled_key), entry.compiled_key, try encodeFn(a, entry));
    }
    pub fn loadFn(self: Store, a: Allocator, key: [32]u8) !?FnEntry {
        const entry = try decodeFn(a, try self.load(a, &fnPath(key), key) orelse return null);
        if (entry.opt_tier != 1 or !std.mem.eql(u8, entry.target_tag, target_tag)) return null;
        if (!std.mem.eql(u8, &entry.compiled_key, &key)) return error.Corrupt;
        return entry;
    }
};

test "store.store_tests. BZJIT04 function publication, collision, replacement and corruption" {
    const t = std.testing;
    var dir = t.tmpDir(.{});
    defer dir.cleanup();
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const store: Store = .{ .dir = dir.dir, .io = t.io };
    const key: [32]u8 = @splat(3);
    var entry: FnEntry = .{ .compiled_key = key, .summary = .{ .fn_valid = @splat(9), .clobber_mask = 7 }, .words = &.{ 0x94000000, 0, 0, 0, 0, 0xd65f03c0 }, .frame_size = 16, .calls = &.{.{ .word_idx = 0, .callee = 2 }}, .extern_syms = &.{"puts"}, .extern_patches = &.{.{ .word_idx = 1, .rd = 12, .sym_id = 0 }} };
    try t.expect(try store.loadFn(a, key) == null);
    try store.saveFn(a, entry);
    var other = key;
    other[31] = 5;
    try t.expect(try store.loadFn(a, other) == null);
    const hit = (try store.loadFn(a, key)) orelse return error.MissingImage;
    try t.expectEqualDeep(entry, hit);
    var small = entry;
    small.opt_tier = 2;
    try t.expectEqualDeep(small, try decodeFn(a, try encodeFn(a, small)));
    try store.saveFn(a, small);
    try t.expect(try store.loadFn(a, key) == null);
    small.opt_tier = 3;
    try t.expectError(error.Corrupt, decodeFn(a, try encodeFn(a, small)));
    entry.frame_size = 32;
    try store.saveFn(a, entry);
    try t.expectEqual(@as(u32, 32), (try store.loadFn(a, key)).?.frame_size);
    const name = Store.fnPath(key);
    const raw = try dir.dir.readFileAlloc(t.io, &name, a, .limited(4096));
    raw[10] ^= 1;
    try dir.dir.writeFile(t.io, .{ .sub_path = &name, .data = raw });
    try t.expectError(error.Corrupt, store.loadFn(a, key));
    entry.calls = &.{.{ .word_idx = 6, .callee = 0 }};
    try t.expectError(error.Corrupt, decodeFn(a, try encodeFn(a, entry)));
}

test "store.store_tests. BZJIT04 module summary table and checked boundaries" {
    const t = std.testing;
    var scratch = std.heap.ArenaAllocator.init(t.allocator);
    defer scratch.deinit();
    const a = scratch.allocator();
    var m: types.CompiledModule = .{ .code_words = 1 };
    try m.words.append(a, 0xd65f03c0);
    try m.fn_byte_offsets.append(a, 0);
    try m.fn_frame_sizes.append(a, 16);
    const image: Image = .{ .main = 0, .kind = .scalar, .size = 8, .compiled = m, .opt_tier = 1, .summaries = &.{.{ .fn_valid = @splat(7), .clobber_mask = 3, .flags = .{ .has_const_ret = true, .readonly = true, .nounwind = true, .cold = true }, .param_noalias_mask = 1 << 31, .inline_cost = 65538, .const_ret = 42 }} };
    const bytes = try encode(a, image);
    try t.expectEqualStrings("BZJIT04", bytes[0..7]);
    const old = try a.dupe(u8, bytes);
    @memcpy(old[0..7], "BZJIT03");
    try t.expectError(error.Corrupt, decode(a, old));
    const hit = try decode(a, bytes);
    try t.expectEqualDeep(image.summaries, hit.summaries);
    try t.expectEqualSlices(u32, m.words.items, hit.compiled.words.items);
    try t.expectError(error.Corrupt, decodeFn(a, bytes));
    for (0..bytes.len) |end| {
        if (decode(a, bytes[0..end])) |_| return error.TruncationAccepted else |err| switch (err) {
            error.EndOfStream, error.Corrupt => {},
            else => return err,
        }
    }
    m.fn_byte_offsets.items[0] = 1;
    try t.expectError(error.Corrupt, decode(a, try encode(a, image)));
}
