//! Eager AArch64 image before JitArena.load applies process-local relocations.
//! Never serialize lazy trampolines, arena addresses or resolved symbols.
const std = @import("std");
const aarch64 = @import("../codegen/aarch64.zig");
const Allocator = std.mem.Allocator;
const magic = "BZJIT01";

pub const Image = struct {
    compiled: aarch64.CompiledModule,
    main: u32,
    kind: enum { scalar, void_ret, sret, result },
    size: usize,
};

fn put(w: *std.Io.Writer, value: usize) !void {
    var b: [4]u8 = undefined;
    std.mem.writeInt(u32, &b, std.math.cast(u32, value) orelse return error.ImageTooLarge, .little);
    try w.writeAll(&b);
}

pub fn encode(a: Allocator, image: Image) ![]const u8 {
    var buf = std.Io.Writer.Allocating.init(a);
    const w = &buf.writer;
    const m = image.compiled;
    try w.writeAll(magic);
    try put(w, image.main);
    try put(w, @backingInt(image.kind));
    try put(w, image.size);
    try put(w, m.code_words);
    for ([_][]const u32{ m.words.items, m.fn_byte_offsets.items, m.fn_frame_sizes.items }) |items| {
        try put(w, items.len);
        try w.writeAll(std.mem.sliceAsBytes(items));
    }
    try put(w, m.extern_syms.items.len);
    for (m.extern_syms.items) |name| {
        try put(w, name.len);
        try w.writeAll(name);
    }
    inline for (.{ m.global_patches.items, m.extern_patches.items }, .{ "offset", "sym_id" }) |patches, field| {
        try put(w, patches.len);
        for (patches) |p| {
            try put(w, p.word_idx);
            try put(w, @field(p, field));
            try put(w, p.rd);
        }
    }
    return buf.written();
}

fn get(r: *std.Io.Reader) !u32 {
    return std.mem.readInt(u32, (try r.take(4))[0..4], .little);
}

/// The caller owns a scratch arena. Duplicate every borrowed extent slice.
pub fn decode(a: Allocator, bytes: []const u8) !Image {
    var reader = std.Io.Reader.fixed(bytes);
    const r = &reader;
    if (!std.mem.eql(u8, try r.take(magic.len), magic)) return error.Corrupt;
    var image = Image{ .compiled = .{}, .main = try get(r), .kind = switch (try get(r)) {
        0 => .scalar,
        1 => .void_ret,
        2 => .sret,
        3 => .result,
        else => return error.Corrupt,
    }, .size = try get(r) };
    const m = &image.compiled;
    m.code_words = try get(r);
    for ([_]*std.ArrayList(u32){ &m.words, &m.fn_byte_offsets, &m.fn_frame_sizes }) |list| {
        const n: usize = try get(r);
        if (n > r.bufferedLen() / 4) return error.Corrupt;
        @memcpy(std.mem.sliceAsBytes(try list.addManyAsSlice(a, n)), try r.take(n * 4));
    }
    const offsets = m.fn_byte_offsets.items;
    if (m.code_words > m.words.items.len or image.main >= offsets.len or offsets.len != m.fn_frame_sizes.items.len or offsets[image.main] / 4 >= m.code_words) return error.Corrupt;
    for (offsets) |off| if (off % 4 != 0 or off / 4 > m.code_words) return error.Corrupt;
    const symbols = try get(r);
    for (0..symbols) |_| {
        const len = try get(r);
        try m.extern_syms.append(a, try a.dupe(u8, try r.take(len)));
    }
    inline for (.{ &m.global_patches, &m.extern_patches }, .{ "offset", "sym_id" }, 0..) |list, field, i| {
        const count = try get(r);
        for (0..count) |_| {
            const idx = try get(r);
            const value = try get(r);
            const rd = try get(r);
            if (idx > m.code_words or m.code_words - idx < 4 or rd > 31 or (i == 1 and value >= symbols)) return error.Corrupt;
            const patch = try list.addOne(a);
            patch.word_idx = idx;
            @field(patch, field) = value;
            patch.rd = @intCast(rd);
        }
    }
    if (r.bufferedLen() != 0) return error.Corrupt;
    return image;
}
