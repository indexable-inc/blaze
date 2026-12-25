//! Relocatable ARM64 images before JIT installation.
//! The caller owns a scratch arena. decode owns its copies.
const std = @import("std");
const dense = @import("../store/dense.zig");
const types = @import("aarch64/types.zig");
const DataPointer = @import("common.zig").DataPointer;
const ssa = @import("../ir/ssa/mod.zig");
const Allocator = std.mem.Allocator;
const Io = std.Io;
const mem = std.mem;
const magic = "BZJIT05";
pub const FnSummary = @import("fn_summary.zig").FnSummary;

const default_tag = target_tag;

pub const Image = struct {
    compiled: types.CompiledModule,
    main: u32,
    kind: enum { scalar, void_ret, sret, result },
    size: usize,
    opt_tier: u8 = 0,
    target_tag: []const u8 = default_tag,
    summaries: []const FnSummary = &.{},
};

pub fn put(w: *Io.Writer, value: usize) !void {
    var b: [4]u8 = undefined;
    mem.writeInt(u32, &b, std.math.cast(u32, value) orelse return error.ImageTooLarge, .little);
    try w.writeAll(&b);
}

pub fn get(r: *Io.Reader) !u32 {
    return mem.readInt(u32, (try r.take(4))[0..4], .little);
}

fn writeSlice(w: *Io.Writer, items: anytype) !void {
    try put(w, items.len);
    try w.writeAll(dense.bytes(items));
}

fn readSlice(comptime T: type, a: Allocator, r: *Io.Reader) ![]T {
    const n: usize = try get(r);
    if (n > r.bufferedLen() / @sizeOf(T)) return error.Corrupt;
    const items = try a.alloc(T, n);
    @memcpy(mem.sliceAsBytes(items), try r.take(n * @sizeOf(T)));
    return items;
}

fn writePatches(w: *Io.Writer, patches: anytype) !void {
    try put(w, patches.len);
    for (patches) |p| {
        if (p.part != .site) return error.UnsupportedOp;
        try put(w, p.word_idx);
        if (@TypeOf(p) == types.GlobalPatch) try writeTarget(w, p.target) else try put(w, p.sym_id);
        try put(w, p.rd);
    }
}

/// Which case of the union, then its number.
fn writeTarget(w: *Io.Writer, target: anytype) !void {
    try put(w, @backingInt(std.meta.activeTag(target)));
    switch (target) {
        inline else => |value| if (@TypeOf(value) == ssa.ImportAddress) {
            try put(w, value.sym);
            try put(w, @as(u32, @bitCast(value.distance)));
        } else try put(w, value),
    }
}

fn readTarget(comptime T: type, r: *Io.Reader) !T {
    const tag = try get(r);
    const value = try get(r);
    return switch (std.enums.fromInt(std.meta.Tag(T), tag) orelse return error.Corrupt) {
        inline else => |t| @unionInit(
            T,
            @tagName(t),
            if (@FieldType(T, @tagName(t)) == ssa.ImportAddress)
                .{ .sym = value, .distance = @bitCast(try get(r)) }
            else
                value,
        ),
    };
}

fn readPatches(comptime T: type, a: Allocator, r: *Io.Reader, words: usize) ![]T {
    const n = try get(r);
    if (n > r.bufferedLen() / (if (T == types.GlobalPatch) 16 else 12)) return error.Corrupt;
    const items = try a.alloc(T, n);
    for (items) |*p| {
        // The writer refuses any part but `.site`.
        const word = try get(r);
        p.* = if (T == types.GlobalPatch)
            .{ .word_idx = word, .target = try readTarget(@FieldType(T, "target"), r), .rd = undefined }
        else
            .{ .word_idx = word, .sym_id = try get(r), .rd = undefined };
        if (word > words or words - word < p.words()) return error.Corrupt;
        p.rd = std.math.cast(u5, try get(r)) orelse return error.Corrupt;
    }
    return items;
}

/// The globals before any address is in them: `JitArena.load` fills in the addresses of its own mapping,
/// and only then makes the block of each thread from the last bytes.
fn writeData(w: *Io.Writer, m: types.CompiledModule) !void {
    if (ssa.Section.needLoader(m.sections)) return error.NeedsLoader;
    try writeSlice(w, m.globals);
    try put(w, m.globals_alignment);
    try put(w, m.data_pointers.len);
    for (m.data_pointers) |p| {
        try put(w, p.at);
        try writeTarget(w, p.target);
    }
    try writeSlice(w, m.threads.offsets);
    if (m.threads.offsets.len != 0) {
        for ([_]u32{ m.threads.at, m.threads.size, m.threads.alignment }) |value| try put(w, value);
    }
}

fn readData(a: Allocator, r: *Io.Reader, m: *types.CompiledModule) !void {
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

pub fn encode(a: Allocator, image: Image) ![]const u8 {
    var buf = Io.Writer.Allocating.init(a);
    errdefer buf.deinit();
    const w = &buf.writer;
    try w.writeAll(magic);
    try w.writeByte(image.opt_tier);
    try writeSlice(w, image.target_tag);
    const m = image.compiled;
    // The entry has no place for the tables, and a loader must know of the pads.
    if (m.unwind.pads) return error.NoUnwindTables;
    try put(w, image.main);
    try put(w, @backingInt(image.kind));
    try put(w, image.size);
    try put(w, m.code_words);
    try writeSlice(w, image.summaries);
    try writeSlice(w, m.words.items);
    try writeSlice(w, m.fn_byte_offsets.items);
    try writeSlice(w, m.fn_frame_sizes.items);
    try writeData(w, m);
    try put(w, m.extern_syms.items.len);
    for (m.extern_syms.items) |sym| try writeSlice(w, sym);
    try writePatches(w, m.global_patches.items);
    try writePatches(w, m.extern_patches.items);
    return buf.toOwnedSlice();
}

pub fn decode(a: Allocator, bytes: []const u8) !Image {
    var reader = Io.Reader.fixed(bytes);
    const r = &reader;
    if (!mem.eql(u8, try r.take(magic.len), magic)) return error.Corrupt;
    var out: Image = undefined;
    out.opt_tier = try r.takeByte();
    if (out.opt_tier > 2) return error.Corrupt;
    out.target_tag = try readSlice(u8, a, r);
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
    if (m.code_words > m.words.items.len or
        out.main >= offsets.len or
        offsets.len != m.fn_frame_sizes.items.len or
        offsets[out.main] / 4 >= m.code_words or
        (out.summaries.len != 0 and out.summaries.len != offsets.len))
    {
        return error.Corrupt;
    }
    for (offsets) |off| if (off % 4 != 0 or off / 4 > m.code_words) return error.Corrupt;
    try readData(a, r, m);
    const symbols = try get(r);
    if (symbols > r.bufferedLen() / 4) return error.Corrupt;
    const names = try a.alloc([]u8, symbols);
    for (names) |*name| name.* = try readSlice(u8, a, r);
    m.extern_syms = .fromOwnedSlice(names);
    m.global_patches = .fromOwnedSlice(try readPatches(types.GlobalPatch, a, r, m.code_words));
    for (m.global_patches.items) |p| switch (p.target) {
        .global => {},
        .thread => |number| _ = m.threads.offset(number) catch return error.Corrupt,
    };
    for (m.data_pointers) |p| if (p.target == .external and p.target.external.sym >= symbols) return error.Corrupt;
    m.extern_patches = .fromOwnedSlice(try readPatches(types.ExternPatch, a, r, m.code_words));
    for (m.extern_patches.items) |p| if (p.sym_id >= symbols) return error.Corrupt;
    if (r.bufferedLen() != 0) return error.Corrupt;
    return out;
}

const host = @import("builtin");
pub const target_tag = "aarch64-" ++
    @tagName(host.os.tag) ++
    "-" ++
    @tagName(host.abi) ++
    "/" ++
    magic ++
    "/" ++
    @import("sources").version;

test "store.store_tests. BZJIT05 module summary table and checked boundaries" {
    const t = std.testing;
    var scratch = std.heap.ArenaAllocator.init(t.allocator);
    defer scratch.deinit();
    const a = scratch.allocator();
    var m: types.CompiledModule = .{ .code_words = 1 };
    try m.words.append(a, 0xd65f03c0);
    try m.fn_byte_offsets.append(a, 0);
    try m.fn_frame_sizes.append(a, 16);
    const image: Image = .{
        .main = 0,
        .kind = .scalar,
        .size = 8,
        .compiled = m,
        .opt_tier = 1,
        .summaries = &.{.{
            .fn_valid = @splat(7),
            .clobber_mask = 3,
            .flags = .{ .has_const_ret = true, .readonly = true, .nounwind = true, .cold = true },
            .param_noalias_mask = 1 << 31,
            .inline_cost = 65538,
            .const_ret = 42,
        }},
    };
    const bytes = try encode(a, image);
    try t.expectEqualStrings("BZJIT05", bytes[0..7]);
    const old = try a.dupe(u8, bytes);
    @memcpy(old[0..7], "BZJIT04");
    try t.expectError(error.Corrupt, decode(a, old));
    const hit = try decode(a, bytes);
    try t.expectEqualDeep(image.summaries, hit.summaries);
    try t.expectEqualSlices(u32, m.words.items, hit.compiled.words.items);
    for (0..bytes.len) |end| {
        if (decode(a, bytes[0..end])) |_| return error.TruncationAccepted else |err| switch (err) {
            error.EndOfStream, error.Corrupt => {},
            else => return err,
        }
    }
    m.fn_byte_offsets.items[0] = 1;
    try t.expectError(error.Corrupt, decode(a, try encode(a, image)));
}
