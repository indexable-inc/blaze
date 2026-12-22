const support = @import("../store/store_tests/support.zig");
const std = @import("std");
const gpa = std.testing.allocator;
const extents = @import("../store/extents.zig");
const side = @import("debug_sidecar.zig");
const debug_files = [_][]const u8{ "main.rs", "lib.rs" };
const debug_rows = [_]side.Row{
    .{ .pc_off = 0, .file_id = 0, .line = 130, .col = 1 },
    .{ .pc_off = 4, .file_id = 1, .line = 2, .col = 130 },
    .{ .pc_off = 132, .file_id = 0, .line = 17, .col = 3 },
};

test "debug sidecar incremental extent, relocatable maps and crash lookup" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const n = 1000;
    const buffers = try gpa.alloc([128]u8, n);
    defer gpa.free(buffers);
    const ranges = try gpa.alloc(side.Range, n);
    defer gpa.free(ranges);
    var records: [n]side.Record = undefined;
    var entries: [n]extents.Entry = undefined;
    for (ranges, 0..) |*range, i| {
        range.* = .{ .base_pc = 0x100004000 + i * 256, .size = 144, .map = .{ .name = if (i % 2 == 0) "even" else "odd", .rows = &debug_rows, .id = extents.hash(std.mem.asBytes(&i)) } };
    }
    var total: usize = 0;
    const start = support.now();
    for (ranges, buffers, &records, &entries) |range, *buf, *rec, *entry| {
        var w = std.Io.Writer.fixed(buf);
        rec.* = try range.map.encode(&w);
        entry.* = .{ .bytes = w.buffered() };
        total += entry.bytes.len;
    }
    const encode_us = support.elapsed(start) / 1000;
    try extents.write(gpa, t.io, tmp.dir, "base", &entries);
    var base = try extents.open(gpa, t.io, tmp.dir, "base");
    defer base.deinit();
    var loaded: usize = 0;
    defer for (ranges[0..loaded]) |range| gpa.free(range.map.rows);
    for (ranges, &records) |*range, rec| {
        const decoded = try rec.load(gpa, &base);
        const expected = range.map;
        range.map = decoded;
        loaded += 1;
        try t.expectEqual(expected.id, decoded.id);
        try t.expectEqualStrings(expected.name, decoded.name);
        try t.expectEqualDeep(expected.rows, decoded.rows);
    }
    const index = try side.SidecarIndex.init(&debug_files, ranges);
    try t.expect(index.symbolize(ranges[0].base_pc - 1) == null);
    for (ranges) |range| {
        for (debug_rows, [_]u32{ 3, 131, 143 }) |row, last| {
            for ([_]u32{ row.pc_off, last }) |off| {
                const loc = index.symbolize(range.base_pc + off) orelse return error.NoLocation;
                try t.expectEqualStrings(range.map.name, loc.fn_name);
                try t.expectEqualStrings(debug_files[row.file_id], loc.file);
                try t.expectEqual(row.line, loc.line);
                try t.expectEqual(row.col, loc.col);
            }
        }
        try t.expect(index.symbolize(range.base_pc + range.size) == null);
    }
    const lookup_start = support.now();
    var sum: u64 = 0;
    for (0..10000) |i| sum += (index.symbolize(ranges[(i * 313) % n].base_pc + 4) orelse return error.NoLocation).line;
    const ns = support.elapsed(lookup_start) / 10000;
    try t.expectEqual(20000, sum);
    std.debug.print("[debug sidecar] 1000 functions encode_us={d} bytes/fn={d} lookup={d} ns/frame\n", .{ encode_us, total / n, ns });
    // Append a singleton extent. Only the manifest slot for the changed body moves.
    const before = records;
    var edit = ranges[17].map;
    edit.id = extents.hash("changed body");
    edit.rows = debug_rows[0..2];
    var buf: [128]u8 = undefined;
    var writer = std.Io.Writer.fixed(&buf);
    records[17] = try edit.encode(&writer);
    try extents.write(gpa, t.io, tmp.dir, "delta", &.{.{ .bytes = writer.buffered() }});
    var delta = try extents.open(gpa, t.io, tmp.dir, "delta");
    defer delta.deinit();
    const changed = try records[17].load(gpa, &delta);
    defer gpa.free(changed.rows);
    try t.expectEqualDeep(edit.rows, changed.rows);
    for (&records, &before, 0..) |rec, old, i| {
        try t.expectEqual(i != 17, std.mem.eql(u8, &rec.id, &old.id));
        try t.expectEqual(i != 17, std.mem.eql(u8, &rec.digest, &old.digest));
        try t.expect(delta.lookup(old.digest) == null);
    }
}

fn verifyDebugLines(bytes: []const u8, ranges: []const side.Range) !void {
    const t = std.testing;
    var r = std.Io.Reader.fixed(bytes);
    try t.expectEqual(bytes.len - 4, try r.takeInt(u32, .little));
    try t.expectEqualSlices(u8, &.{ 5, 0, 8, 0 }, try r.take(4));
    const header = try r.takeInt(u32, .little);
    const fixed = [_]u8{ 1, 1, 1, 251, 14, 13, 0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1, 1, 1, 8, 1, '.', 0, 1, 1, 8, 2 };
    try t.expectEqualSlices(u8, &fixed, try r.take(fixed.len));
    for (debug_files) |file| {
        try t.expectEqualStrings(file, try r.take(file.len));
        try t.expectEqual(0, try r.takeByte());
    }
    try t.expectEqual(header, bytes.len - r.bufferedLen() - 12);
    for (ranges) |range| {
        try t.expectEqualSlices(u8, &.{ 0, 9, 2 }, try r.take(3));
        var pc = try r.takeInt(u64, .little);
        try t.expectEqual(range.base_pc, pc);
        var line: i64 = 1;
        var file: u32 = 1;
        var col: u32 = 0;
        var count: usize = 0;
        while (true) switch (try r.takeByte()) {
            0 => {
                try t.expectEqualSlices(u8, &.{ 1, 1 }, try r.take(2));
                try t.expectEqual(range.base_pc + range.size, pc);
                try t.expectEqual(range.map.rows.len, count);
                break;
            },
            1 => {
                try t.expect(count < range.map.rows.len);
                const expected = range.map.rows[count];
                try t.expectEqual(range.base_pc + expected.pc_off, pc);
                try t.expectEqual(expected.line, line);
                try t.expectEqual(expected.file_id, file);
                try t.expectEqual(expected.col, col);
                count += 1;
            },
            2 => pc = try std.math.add(u64, pc, try r.takeLeb128(u64)),
            3 => line = try std.math.add(i64, line, try r.takeLeb128(i64)),
            4 => file = try r.takeLeb128(u32),
            5 => col = try r.takeLeb128(u32),
            else => return error.InvalidOpcode,
        };
    }
    try t.expectEqual(0, r.bufferedLen());
}

test "debug sidecar DWARF5 and Mach-O dSYM structural verification" {
    const t = std.testing;
    const ranges = [_]side.Range{
        .{ .base_pc = 0x100004000, .size = 144, .map = .{ .id = extents.hash("a"), .name = "alpha", .rows = &debug_rows } },
        .{ .base_pc = 0x100004100, .size = 160, .map = .{ .id = extents.hash("b"), .name = "beta", .rows = &debug_rows } },
    };
    const index = try side.SidecarIndex.init(&debug_files, &ranges);
    const dwarf = try side.emitDwarf5Sidecar(gpa, index);
    defer gpa.free(dwarf.line);
    defer gpa.free(dwarf.info);
    try verifyDebugLines(dwarf.line, &ranges);
    const uuid = "0123456789abcdef".*;
    const macho = try side.emitDsymMacho(gpa, uuid, index);
    defer gpa.free(macho);
    var r = std.Io.Reader.fixed(macho);
    for ([_]u32{ 0xfeedfacf, 0x0100000c, 0, 10, 2, 24 + 72 + 3 * 80 }) |value| try t.expectEqual(value, try r.takeInt(u32, .little));
    _ = try r.take(8);
    for ([_]u32{ 0x1b, 24 }) |value| try t.expectEqual(value, try r.takeInt(u32, .little));
    try t.expectEqualSlices(u8, &uuid, try r.take(16));
    try t.expectEqual(0x19, try r.takeInt(u32, .little));
    try t.expectEqual(72 + 3 * 80, try r.takeInt(u32, .little));
    const segment = "__DWARF\x00\x00\x00\x00\x00\x00\x00\x00\x00";
    try t.expectEqualStrings(segment, try r.take(16));
    _ = try r.take(16);
    const offset = try r.takeInt(u64, .little);
    const size = try r.takeInt(u64, .little);
    try t.expect(offset >= 368 and offset <= macho.len and size <= macho.len - offset);
    _ = try r.take(8);
    try t.expectEqual(3, try r.takeInt(u32, .little));
    _ = try r.take(4);
    var last = offset;
    for ([_][]const u8{ "__debug_line", "__debug_info", "__debug_abbrev" }, [_][]const u8{ dwarf.line, dwarf.info, dwarf.abbrev }) |name, data| {
        try t.expectEqualStrings(name, std.mem.sliceTo(try r.take(16), 0));
        try t.expectEqualStrings(segment, try r.take(16));
        _ = try r.take(8);
        try t.expectEqual(data.len, try r.takeInt(u64, .little));
        const at = try r.takeInt(u32, .little);
        try t.expect(at >= last and at <= offset + size and data.len <= offset + size - at);
        try t.expectEqualSlices(u8, data, macho[at..][0..data.len]);
        last = at + data.len;
        _ = try r.take(28);
    }
}

test "debug sidecar rejects invalid ranges, stale handles and truncated records" {
    const t = std.testing;
    const id = extents.hash("body");
    var range = side.Range{ .base_pc = 128, .size = 144, .map = .{ .id = id, .name = "f", .rows = &debug_rows } };
    try t.expectError(error.Overlap, side.SidecarIndex.init(&debug_files, &.{ range, range }));
    try t.expectError(error.InvalidRow, side.SidecarIndex.init(debug_files[0..1], &.{range}));
    range.base_pc = std.math.maxInt(u64);
    try t.expectError(error.Overflow, side.SidecarIndex.init(&debug_files, &.{range}));
    var buf: [128]u8 = undefined;
    var w = std.Io.Writer.fixed(&buf);
    var rec = try range.map.encode(&w);
    const truncated = w.buffered()[0 .. w.end - 1];
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    try extents.write(gpa, t.io, tmp.dir, "partial", &.{.{ .bytes = truncated }});
    var pack = try extents.open(gpa, t.io, tmp.dir, "partial");
    defer pack.deinit();
    try t.expectError(error.MissingRecord, rec.load(gpa, &pack));
    rec.digest = extents.hash(truncated);
    rec.id = extents.hash("other");
    try t.expectError(error.WrongRecord, rec.load(gpa, &pack));
    rec.id = id;
    try t.expectError(error.EndOfStream, rec.load(gpa, &pack));
}
