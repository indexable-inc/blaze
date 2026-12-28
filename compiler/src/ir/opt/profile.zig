//! External sampler counts for one native program. Rows stay in linker symbol
//! order, since the same source definition can have multiple instances.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const digest = ssa.digest;
const A = std.mem.Allocator;
const S = []const u8;
const assert = std.debug.assert;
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
    assert(offsets.len == lens.len);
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

const Span = struct {
    start: u64,
    end: u64,

    fn before(_: void, x: Span, y: Span) bool {
        return if (x.start != y.start) x.start < y.start else x.end < y.end;
    }
};

fn validateNonOverlappingSpans(spans: []Span) !void {
    if (spans.len == 0) return error.InvalidMap;
    std.mem.sort(Span, spans, {}, Span.before);
    for (1..spans.len) |i| {
        if (spans[i].start < spans[i - 1].end) return error.InvalidMap;
    }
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
    assert(offsets.len == lens.len);
    if (text_size == 0) return error.InvalidMap;
    _ = math.add(u64, text_addr, text_size) catch return error.InvalidMap;
    _ = math.add(u64, text_offset, text_size) catch return error.InvalidMap;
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
    try validateNonOverlappingSpans(spans[0..nonempty]);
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

fn validHexId(text: S) bool {
    if (text.len != 32) return false;
    for (text) |c| if (!std.ascii.isHex(c)) return false;
    return true;
}

/// Parse span presence (`len != 0`) from an optional map header line (`blaze-elf-v1`,
/// `blaze-macho-v2`, or `blaze-macho-v1`). Returns `null` when `header` has no map prefix.
fn parseMapHasCode(a: A, header: S, n: usize) !?[]const bool {
    const is_elf = std.mem.startsWith(u8, header, elf_prefix);
    const is_macho_v2 = std.mem.startsWith(u8, header, mach_prefix_v2);
    const is_macho_v1 = std.mem.startsWith(u8, header, mach_prefix);
    if (!is_elf and !is_macho_v2 and !is_macho_v1) return null;

    var info = std.mem.tokenizeScalar(u8, header, ' ');
    _ = info.next();
    const id = info.next() orelse return error.InvalidMap;
    if (!validHexId(id)) return error.InvalidMap;
    const limit = if (is_elf) blk: {
        const text_addr = fmt.parseInt(u64, info.next() orelse return error.InvalidMap, 16) catch
            return error.InvalidMap;
        const text_offset = fmt.parseInt(u64, info.next() orelse return error.InvalidMap, 16) catch
            return error.InvalidMap;
        const text_size = fmt.parseInt(u64, info.next() orelse return error.InvalidMap, 16) catch
            return error.InvalidMap;
        if (text_size == 0) return error.InvalidMap;
        _ = math.add(u64, text_addr, text_size) catch return error.InvalidMap;
        _ = math.add(u64, text_offset, text_size) catch return error.InvalidMap;
        break :blk text_size;
    } else fmt.parseInt(u64, info.next() orelse return error.InvalidMap, 16) catch return error.InvalidMap;

    const has_code = try a.alloc(bool, n);
    errdefer a.free(has_code);
    if (is_elf or is_macho_v2) {
        const spans = try a.alloc(Span, n);
        defer a.free(spans);
        var nonempty: usize = 0;
        for (has_code) |*present| {
            const token = info.next() orelse return error.InvalidMap;
            const colon = std.mem.findScalar(u8, token, ':') orelse return error.InvalidMap;
            const start = fmt.parseInt(u64, token[0..colon], 16) catch return error.InvalidMap;
            const len = fmt.parseInt(u64, token[colon + 1 ..], 16) catch return error.InvalidMap;
            const span_end = math.add(u64, start, len) catch return error.InvalidMap;
            if (span_end > limit) return error.InvalidMap;
            present.* = len != 0;
            if (len != 0) {
                spans[nonempty] = .{ .start = start, .end = span_end };
                nonempty += 1;
            }
        }
        if (info.next() != null) return error.InvalidMap;
        try validateNonOverlappingSpans(spans[0..nonempty]);
        return has_code;
    }

    if (n == 0) return error.InvalidMap;
    const starts = try a.alloc(u64, n);
    defer a.free(starts);
    for (starts, 0..) |*start, i| {
        start.* = fmt.parseInt(u64, info.next() orelse return error.InvalidMap, 16) catch return error.InvalidMap;
        if (start.* > limit or (i != 0 and start.* < starts[i - 1])) return error.InvalidMap;
    }
    if (starts[0] == limit or info.next() != null) return error.InvalidMap;
    for (has_code, 0..) |*present, i| {
        const next_start = if (i + 1 < n) starts[i + 1] else limit;
        present.* = starts[i] != next_start;
    }
    return has_code;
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
            f.profile_cold = false;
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
        assert(p.symbols.len == p.module.functions.items.len);
        var lines = std.mem.splitScalar(u8, text, '\n');
        const first = lines.first();
        const has_map_header = std.mem.startsWith(u8, first, mach_prefix) or
            std.mem.startsWith(u8, first, mach_prefix_v2) or
            std.mem.startsWith(u8, first, elf_prefix);
        const key = if (has_map_header)
            lines.next() orelse return error.IncompleteProfile
        else
            first;
        if (!std.mem.eql(u8, key, try p.header(a))) return error.StaleProfile;
        const has_code = if (has_map_header) try parseMapHasCode(a, first, p.symbols.len) else null;
        defer if (has_code) |present| a.free(present);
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
            if (count == 0) {
                // A zero-length span emitted no instructions in the profiled binary
                // (inlined or elided), so zero samples cannot prove it is cold.
                if (has_code) |present| if (!present[id]) continue;
                f.profile_count = 0;
                f.profile_cold = !f.attrs.cold;
                f.attrs.cold = true;
            } else {
                measured = true;
                f.profile_count = count;
                f.attrs.cold = false;
                f.profile_cold = false;
            }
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

test "apply ignores zero counts on zero-length map spans and marks only emitted zero spans profile_cold" {
    const t = std.testing;
    var mem = std.heap.ArenaAllocator.init(t.allocator);
    defer mem.deinit();
    const a = mem.allocator();
    var m: ssa.Module = .{};
    const names = [_]S{ "hot", "inlined", "src_cold_inlined", "cold_emitted", "src_cold_emitted" };
    for (names, 0..) |name, i| {
        var b = try ssa.SsaBuilder.init(a, name, &.{}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.ret(try b.constU64(i + 1));
        var f = try b.finish();
        if (i == 2 or i == 4) f.attrs.cold = true;
        _ = try m.addFunction(a, f);
    }
    const p: Program = .{ .module = &m, .target = "x86_64-unknown-linux-gnu", .symbols = &names };
    const counts = try std.mem.concat(
        a,
        u8,
        &.{
            try p.header(a),
            "\n50\thot\n0\tinlined\n0\tsrc_cold_inlined\n0\tcold_emitted\n0\tsrc_cold_emitted\n",
        },
    );
    const elf_mapped = try elfMapSpans(
        a,
        counts,
        @splat(0xcd),
        0x401000,
        0x1000,
        0x60,
        &.{ 0x0, 0x20, 0x20, 0x20, 0x40 },
        &.{ 0x20, 0x0, 0x0, 0x20, 0x20 },
    );
    const macho_v2_mapped = try machMapSpans(
        a,
        counts,
        @splat(0xab),
        0x4000,
        0x60,
        &.{ 0x0, 0x20, 0x20, 0x20, 0x40 },
        &.{ 0x20, 0x0, 0x0, 0x20, 0x20 },
    );
    const macho_v1_mapped = try machMap(
        a,
        counts,
        @splat(0xab),
        0x4000,
        0x60,
        &.{ 0x0, 0x20, 0x20, 0x20, 0x40 },
    );
    for ([_]S{ elf_mapped, macho_v2_mapped, macho_v1_mapped }) |mapped| {
        const view = try p.apply(a, mapped);
        try t.expectEqual(@as(u64, 50), view.functions.items[0].profile_count);
        try t.expect(!view.functions.items[0].attrs.cold and !view.functions.items[0].profile_cold);
        // Zero-length span with 0 count is treated as unknown (`-`): never marked cold.
        try t.expect(!view.functions.items[1].attrs.cold and !view.functions.items[1].profile_cold);
        // Source #[cold] on a zero-length span stays source-cold (not profile_cold).
        try t.expect(view.functions.items[2].attrs.cold and !view.functions.items[2].profile_cold);
        // Non-zero span with 0 count is marked profile_cold (attrs.cold = true, profile_cold = true).
        try t.expect(view.functions.items[3].attrs.cold and view.functions.items[3].profile_cold);
        // Source #[cold] on an emitted zero-sample span stays source-cold (profile_cold = false).
        try t.expect(view.functions.items[4].attrs.cold and !view.functions.items[4].profile_cold);
    }
    const bad_map = try std.mem.concat(
        a,
        u8,
        &.{ "blaze-elf-v1 cdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcd 401000 1000 40 0:20\n", counts },
    );
    try t.expectError(error.InvalidMap, p.apply(a, bad_map));
    const overlap_map = try std.mem.concat(
        a,
        u8,
        &.{ "blaze-elf-v1 cdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcd 401000 1000 60 0:20 10:20 30:0 30:10 40:10\n", counts },
    );
    try t.expectError(error.InvalidMap, p.apply(a, overlap_map));
    const stale_map =
        "blaze-elf-v1 cdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcd 401000 1000 40 0:20\n" ++
        "blaze-samples-v1 x86_64-unknown-linux-gnu 0000000000000000\n50\thot\n";
    try t.expectError(error.StaleProfile, p.apply(a, stale_map));
}
