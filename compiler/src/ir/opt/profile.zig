//! External sampler counts for one native program. Rows stay in linker symbol
//! order, since the same source definition can have multiple instances.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const digest = ssa.digest;
const A = std.mem.Allocator;
const S = []const u8;
const fmt = std.fmt;
const Io = std.Io;
const math = std.math;

pub const max_bytes = 64 << 20;

const mach_prefix = "blaze-macho-v1 ";
const mach_prefix_v2 = "blaze-macho-v2 ";
const elf_prefix = "blaze-elf-v1 ";

/// Relative PCs survive ASLR and symbol stripping. Keep the sampler metadata
/// on a separate line so the same template also accepts manual counts.
pub fn machMap(a: A, template: S, uuid: [16]u8, start: u32, size: u64, offsets: []const u32) !S {
    var text: Io.Writer.Allocating = .init(a);
    try text.writer.print(mach_prefix ++ "{s} {x}", .{
        fmt.bytesToHex(uuid, .lower),
        try math.add(u64, start, size),
    });
    for (offsets) |offset| try text.writer.print(" {x}", .{@as(u64, start) + offset});
    try text.writer.writeByte('\n');
    if (text.written().len > max_bytes -| template.len) return error.ProfileTooLarge;
    try text.writer.writeAll(template);
    return text.written();
}

/// Explicit start:len spans for layouts where functions are reordered in `.text`.
pub fn machMapSpans(
    a: A,
    template: S,
    uuid: [16]u8,
    start: u32,
    size: u64,
    offsets: []const u32,
    lens: []const u32,
) !S {
    std.debug.assert(offsets.len == lens.len);
    var text: Io.Writer.Allocating = .init(a);
    try text.writer.print(mach_prefix_v2 ++ "{s} {x}", .{
        fmt.bytesToHex(uuid, .lower),
        try math.add(u64, start, size),
    });
    for (offsets, lens) |offset, len| {
        try text.writer.print(" {x}:{x}", .{ @as(u64, start) + offset, len });
    }
    try text.writer.writeByte('\n');
    if (text.written().len > max_bytes -| template.len) return error.ProfileTooLarge;
    try text.writer.writeAll(template);
    return text.written();
}

/// Explicit `.text`-relative `offset:len` spans for Linux ELF executables.
/// Validates the same span invariants as `sample_report.convert`: non-empty code, non-overlapping
/// nonempty spans within `text_size`, and overflow-free `text_addr` and `text_offset` ranges.
pub fn elfMapSpans(
    a: A,
    template: S,
    img_digest: [16]u8,
    text_addr: u64,
    text_offset: u64,
    text_size: u64,
    offsets: []const u32,
    lens: []const u32,
) !S {
    std.debug.assert(offsets.len == lens.len);
    if (text_size == 0) return error.InvalidMap;
    _ = math.add(u64, text_addr, text_size) catch return error.InvalidMap;
    _ = math.add(u64, text_offset, text_size) catch return error.InvalidMap;
    const Span = struct {
        start: u64,
        end: u64,

        fn before(_: void, x: @This(), y: @This()) bool {
            return if (x.start != y.start) x.start < y.start else x.end < y.end;
        }
    };
    const spans = try a.alloc(Span, offsets.len);
    defer a.free(spans);
    var nonempty: usize = 0;
    for (offsets, lens) |offset, len| {
        const span_end = @as(u64, offset) + @as(u64, len);
        if (span_end > text_size) return error.InvalidMap;
        if (len != 0) {
            spans[nonempty] = .{ .start = offset, .end = span_end };
            nonempty += 1;
        }
    }
    if (nonempty == 0) return error.InvalidMap;
    std.mem.sort(Span, spans[0..nonempty], {}, Span.before);
    for (1..nonempty) |i| {
        if (spans[i].start < spans[i - 1].end) return error.InvalidMap;
    }
    var text: Io.Writer.Allocating = .init(a);
    try text.writer.print(elf_prefix ++ "{s} {x} {x} {x}", .{
        fmt.bytesToHex(img_digest, .lower),
        text_addr,
        text_offset,
        text_size,
    });
    for (offsets, lens) |offset, len| {
        try text.writer.print(" {x}:{x}", .{ offset, len });
    }
    try text.writer.writeByte('\n');
    if (text.written().len > max_bytes -| template.len) return error.ProfileTooLarge;
    try text.writer.writeAll(template);
    return text.written();
}

pub const Program = struct {
    module: *const ssa.Module,
    target: S,
    symbols: []const S,

    fn header(p: Program, a: A) !S {
        var key = std.hash.Wyhash.init(digest.data(p.module));
        digest.add(&key, p.module.functions.items);
        digest.add(&key, p.symbols);
        return fmt.allocPrint(a, "blaze-samples-v1 {s} {x:0>16}", .{ p.target, key.final() });
    }

    // The mangler's final hash is a module-local ordinal. Use the path and
    // the actual SSA instead, including the paths of direct references.
    fn path(name: S) S {
        if (name.len >= 23 and
            std.mem.startsWith(u8, name, "_ZN") and
            std.mem.startsWith(u8, name[name.len - 20 ..], "17h") and
            name[name.len - 1] == 'E')
        {
            return name[0 .. name.len - 20];
        }
        return name;
    }

    pub fn body(p: Program, id: usize) u64 {
        const f = &p.module.functions.items[id];
        var h = std.hash.Wyhash.init(0);
        digest.add(&h, p.target);
        digest.add(&h, path(p.symbols[id]));
        digest.add(&h, f.signature());
        digest.add(&h, f.blocks.items);
        digest.add(&h, f.phi_incomings.items);
        digest.add(&h, f.call_args.items);
        for (0..f.insts.len) |i| {
            var v = f.insts.get(i);
            if ((v.op == .call or v.op == .fn_ptr) and v.aux < p.symbols.len) {
                digest.add(&h, path(p.symbols[v.aux]));
                v.aux = 0;
            }
            if (v.op == .str_ptr and @as(usize, v.lhs) + v.rhs <= p.module.rodata.items.len) {
                digest.add(&h, p.module.rodata.items[v.lhs..][0..v.rhs]);
                v.lhs = 0;
            }
            digest.add(&h, v);
        }
        return h.final();
    }

    /// A project profile may contain several converted maps. Missing rows
    /// say nothing about a different executable's cold paths.
    pub fn reuse(p: Program, a: A, text: S) !ssa.Module {
        var counts: std.AutoHashMapUnmanaged(u64, u64) = .empty;
        defer counts.deinit(a);
        var rows = std.mem.tokenizeScalar(u8, text, '\n');
        while (rows.next()) |row| {
            if (std.mem.startsWith(u8, row, "blaze-samples-v1 ")) continue;
            var fields = std.mem.splitScalar(u8, row, '\t');
            const field = fields.first();
            if (std.mem.eql(u8, field, "-")) continue;
            const n = fmt.parseInt(u64, field, 10) catch return error.InvalidSampleCount;
            const key = fields.next() orelse return error.InvalidProfileRow;
            if (key.len != 16 or fields.next() == null) return error.InvalidProfileRow;
            const hash = fmt.parseInt(u64, key, 16) catch return error.InvalidProfileRow;
            if (n == 0) continue;
            const slot = try counts.getOrPut(a, hash);
            if (!slot.found_existing) slot.value_ptr.* = 0;
            slot.value_ptr.* +|= n;
        }
        var view = p.module.*;
        view.functions = try p.module.functions.clone(a);
        for (view.functions.items, 0..) |*f, id| {
            if (f.insts.len == 0) continue;
            f.profile_count = counts.get(p.body(id)) orelse continue;
            f.attrs.cold = false;
        }
        return view;
    }

    pub fn template(p: Program, a: A) !S {
        var text: Io.Writer.Allocating = .init(a);
        try text.writer.print("{s}\n", .{try p.header(a)});
        for (p.symbols, 0..) |name, id| {
            if (std.mem.findScalar(u8, name, '\n') != null) return error.InvalidProfileSymbol;
            try text.writer.print("-\t{x:0>16}\t{s}\n", .{ p.body(id), name });
            if (text.written().len > max_bytes) return error.ProfileTooLarge;
        }
        return text.written();
    }

    // Only the headers can change. Never dirty the stored lowering on a
    // malformed profile, a successful build or a subsequent unprofiled build.
    pub fn apply(p: Program, a: A, text: S) !ssa.Module {
        var lines = std.mem.splitScalar(u8, text, '\n');
        const first = lines.first();
        const key = if (std.mem.startsWith(u8, first, mach_prefix) or
            std.mem.startsWith(u8, first, mach_prefix_v2) or
            std.mem.startsWith(u8, first, elf_prefix))
            lines.next() orelse return error.IncompleteProfile
        else
            first;
        if (!std.mem.eql(u8, key, try p.header(a))) return error.StaleProfile;
        var view = p.module.*;
        view.functions = try p.module.functions.clone(a);
        var measured = false;
        for (p.symbols, view.functions.items, 0..) |name, *f, id| {
            const line = lines.next() orelse return error.IncompleteProfile;
            const split = std.mem.findScalar(u8, line, '\t') orelse return error.InvalidProfileRow;
            const label = line[split + 1 ..];
            if (!std.mem.eql(u8, name, label)) {
                if (label.len < 17 or label[16] != '\t' or !std.mem.eql(u8, name, label[17..])) {
                    return error.StaleProfile;
                }
                const hash = fmt.parseInt(u64, label[0..16], 16) catch return error.StaleProfile;
                if (hash != p.body(id)) return error.StaleProfile;
            }
            const field = line[0..split];
            if (std.mem.eql(u8, field, "-")) continue;
            for (field) |c| if (!std.ascii.isDigit(c)) return error.InvalidSampleCount;
            const count = fmt.parseInt(u64, field, 10) catch return error.InvalidSampleCount;
            measured = measured or count != 0;
            f.profile_count = count;
            f.attrs.cold = count == 0;
        }
        if (lines.next()) |tail| if (tail.len != 0 or lines.next() != null) return error.InvalidProfileRow;
        if (!measured) return error.EmptyProfile;
        return view;
    }
};

test "native samples reject stale bodies and keep unmeasured functions unchanged" {
    const t = std.testing;
    var mem = std.heap.ArenaAllocator.init(t.allocator);
    defer mem.deinit();
    const a = mem.allocator();
    var m: ssa.Module = .{};
    var b = try ssa.SsaBuilder.init(a, "f", &.{}, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    try b.ret(try b.constU64(41));
    _ = try m.addFunction(a, try b.finish());
    _ = try m.addFunction(a, .{ .name = "g", .attrs = .{ .cold = true } });
    _ = try m.addFunction(a, .{ .name = "h", .attrs = .{ .cold = true } });
    var p: Program = .{ .module = &m, .target = "arm", .symbols = &.{ "f", "g", "h" } };
    const key = try p.header(a);
    try t.expectError(error.EmptyProfile, p.apply(a, try p.template(a)));
    const counts = try std.mem.concat(a, u8, &.{ key, "\n0\tf\n30\tg\n-\th\n" });
    const mapped = try machMap(a, counts, @splat(0xab), 0x4000, 0x30, &.{ 0, 16, 32 });
    try t.expect(std.mem.startsWith(
        u8,
        mapped,
        "blaze-macho-v1 abababababababababababababababab 4030 4000 4010 4020\n",
    ));
    const view = try p.apply(a, mapped);
    try t.expect(view.functions.items[0].attrs.cold);
    try t.expect(!view.functions.items[1].attrs.cold);
    try t.expectEqual(30, view.functions.items[1].profile_count);
    try t.expectEqual(0, m.functions.items[1].profile_count);
    try t.expect(view.functions.items[2].attrs.cold);
    try t.expect(!m.functions.items[0].attrs.cold and m.functions.items[1].attrs.cold);

    var caller = try ssa.SsaBuilder.init(a, "sampled", &.{.u64}, .u64);
    defer caller.deinit();
    const entry = try caller.createBlock();
    const rare = try caller.createBlock();
    const common = try caller.createBlock();
    caller.switchToBlock(entry);
    try caller.branch(try caller.param(0), common, rare);
    caller.switchToBlock(rare);
    try caller.ret(try caller.call(0, .u64, &.{}));
    caller.switchToBlock(common);
    try caller.ret(try caller.call(1, .u64, &.{}));
    var f = try caller.finish();
    const layout = @import("dce_layout.zig").orderHotColdBlocks;
    try t.expect(!try layout(a, &f, try @import("effects.zig").infer(a, &m)));
    try t.expect(try layout(a, &f, try @import("effects.zig").infer(a, &view)));
    try t.expectEqual(@as(ssa.BlockId, 1), f.terminator(0).rhs);

    try t.expectError(
        error.InvalidSampleCount,
        p.apply(a, try std.mem.concat(a, u8, &.{ key, "\n18446744073709551616\tf" })),
    );
    try t.expectError(error.StaleProfile, p.apply(a, try std.mem.concat(a, u8, &.{ key, "\n1\tg" })));
    try t.expectError(error.IncompleteProfile, p.apply(a, try std.mem.concat(a, u8, &.{ key, "\n1\tf" })));
    const rows = try fmt.allocPrint(a, "8\t{x:0>16}\tf\n", .{p.body(0)});
    const reused = try p.reuse(a, rows);
    try t.expectEqual(8, reused.functions.items[0].profile_count);
    try t.expectEqual(0, m.functions.items[0].profile_count);
    p.target = "x86";
    try t.expectError(error.StaleProfile, p.apply(a, counts));
    p.target = "arm";
    m.functions.items[0].insts.items(.lhs)[1] = 42;
    try t.expectEqual(0, (try p.reuse(a, rows)).functions.items[0].profile_count);
    try t.expectError(error.StaleProfile, p.apply(a, counts));
}

test "elfMapSpans emits blaze-elf-v1 metadata accepted by apply and rejects invalid spans" {
    const t = std.testing;
    var mem = std.heap.ArenaAllocator.init(t.allocator);
    defer mem.deinit();
    const a = mem.allocator();
    var m: ssa.Module = .{};
    var b = try ssa.SsaBuilder.init(a, "hot", &.{}, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    try b.ret(try b.constU64(7));
    _ = try m.addFunction(a, try b.finish());
    _ = try m.addFunction(a, .{ .name = "cold", .attrs = .{ .cold = true } });
    const p: Program = .{ .module = &m, .target = "x86_64-unknown-linux-gnu", .symbols = &.{ "hot", "cold" } };
    const counts = try std.mem.concat(a, u8, &.{ try p.header(a), "\n42\thot\n0\tcold\n" });
    const mapped = try elfMapSpans(a, counts, @splat(0xcd), 0x401000, 0x1000, 0x40, &.{ 0x20, 0x0 }, &.{ 0x20, 0x10 });
    try t.expect(std.mem.startsWith(
        u8,
        mapped,
        "blaze-elf-v1 cdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcd 401000 1000 40 20:20 0:10\n",
    ));
    const view = try p.apply(a, mapped);
    try t.expectEqual(@as(u64, 42), view.functions.items[0].profile_count);
    try t.expect(!view.functions.items[0].attrs.cold);
    try t.expect(view.functions.items[1].attrs.cold);
    // End-boundary empty span sharing a boundary with real code is valid.
    _ = try elfMapSpans(a, counts, @splat(0xcd), 0x401000, 0x1000, 0x40, &.{ 0x0, 0x40 }, &.{ 0x20, 0x0 });
    // Reject out-of-bounds, partial overlap, duplicate nonempty start, all-empty, and file-offset overflow.
    try t.expectError(
        error.InvalidMap,
        elfMapSpans(a, counts, @splat(0xcd), 0x401000, 0x1000, 0x20, &.{ 0x18, 0x0 }, &.{ 0x10, 0x8 }),
    );
    try t.expectError(
        error.InvalidMap,
        elfMapSpans(a, counts, @splat(0xcd), 0x401000, 0x1000, 0x40, &.{ 0x0, 0x10 }, &.{ 0x20, 0x20 }),
    );
    try t.expectError(
        error.InvalidMap,
        elfMapSpans(a, counts, @splat(0xcd), 0x401000, 0x1000, 0x40, &.{ 0x10, 0x10 }, &.{ 0x10, 0x8 }),
    );
    try t.expectError(
        error.InvalidMap,
        elfMapSpans(a, counts, @splat(0xcd), 0x401000, 0x1000, 0x40, &.{ 0x0, 0x20 }, &.{ 0x0, 0x0 }),
    );
    try t.expectError(
        error.InvalidMap,
        elfMapSpans(a, counts, @splat(0xcd), 0x401000, math.maxInt(u64) - 8, 0x20, &.{ 0x0, 0x10 }, &.{ 0x10, 0x10 }),
    );
}
