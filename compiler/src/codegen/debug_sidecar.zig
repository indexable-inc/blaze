//! Relocatable debug records. Keep Record handles in the function manifest.
//! Only the debugger export path materializes absolute addresses.
const std = @import("std");
const ext = @import("../store/extents.zig");
pub const FnValId = @import("../store/ast_splice.zig").FnValId;
const A = std.mem.Allocator;
const B = []const u8;
const W = std.Io.Writer;
pub const Row = struct { pc_off: u32, file_id: u32, line: u32, col: u32 };

fn valid(s: B) bool {
    return s.len != 0 and std.mem.indexOfScalar(u8, s, 0) == null;
}

pub const FnDebugMap = struct {
    id: FnValId,
    name: B,
    rows: []const Row,

    fn check(m: FnDebugMap) !void {
        if (!valid(m.name) or m.rows.len == 0) return error.InvalidMap;
        for (m.rows, 0..) |r, i| if (i != 0 and r.pc_off <= m.rows[i - 1].pc_off) return error.UnsortedRows;
    }

    /// Supply an empty fixed writer. Persist its buffered bytes as one Entry.
    pub fn encode(m: FnDebugMap, w: *W) !Record {
        try m.check();
        if (w.end != 0) return error.NonEmptyBuffer;
        try w.writeAll("BDM1");
        try w.writeAll(&m.id);
        try zstr(w, m.name);
        try w.writeLeb128(m.rows.len);
        var pc: u32 = 0;
        var line: i64 = 0;
        for (m.rows) |r| {
            try w.writeLeb128(r.pc_off - pc);
            try w.writeLeb128(r.file_id);
            try w.writeLeb128(r.line - line);
            try w.writeLeb128(r.col);
            pc = r.pc_off;
            line = r.line;
        }
        return .{ .id = m.id, .digest = ext.hash(w.buffered()) };
    }
};

pub const Record = struct {
    id: FnValId,
    digest: [32]u8,

    /// The name borrows the extent. Caller owns the decoded rows.
    pub fn load(rec: Record, a: A, pack: *const ext.Extent) !FnDebugMap {
        var rd = std.Io.Reader.fixed(pack.lookup(rec.digest) orelse return error.MissingRecord);
        if (!std.mem.eql(u8, try rd.take(4), "BDM1") or !std.mem.eql(u8, try rd.take(32), &rec.id)) return error.WrongRecord;
        const name = try rd.takeSentinel(0);
        const n = try rd.takeLeb128(usize);
        if (n > rd.bufferedLen() / 4) return error.TruncatedRows;
        const rows = try a.alloc(Row, n);
        errdefer a.free(rows);
        var pc: u32 = 0;
        var line: u32 = 0;
        for (rows) |*r| {
            pc = try std.math.add(u32, pc, try rd.takeLeb128(u32));
            const file = try rd.takeLeb128(u32);
            line = std.math.cast(u32, @as(i64, line) + try rd.takeLeb128(i33)) orelse return error.InvalidLine;
            r.* = .{ .pc_off = pc, .file_id = file, .line = line, .col = try rd.takeLeb128(u32) };
        }
        if (rd.bufferedLen() != 0) return error.TrailingBytes;
        const m = FnDebugMap{ .id = rec.id, .name = name, .rows = rows };
        try m.check();
        return m;
    }
};

pub const Range = struct { base_pc: u64, size: u32, map: FnDebugMap };
pub const SourceLoc = struct { file: B, fn_name: B, line: u32, col: u32 };

fn floor(items: anytype, comptime field: []const u8, key: u64) ?usize {
    var lo: usize = 0;
    var hi = items.len;
    while (lo < hi) {
        const mid = lo + (hi - lo) / 2;
        if (@field(items[mid], field) <= key) lo = mid + 1 else hi = mid;
    }
    return if (lo == 0) null else lo - 1;
}

pub const SidecarIndex = struct {
    files: []const B,
    ranges: []const Range,

    /// Borrows immutable tables for allocation-free crash handling.
    pub fn init(files: []const B, ranges: []const Range) !SidecarIndex {
        for (files) |f| if (!valid(f)) return error.InvalidPath;
        var end: u64 = 0;
        for (ranges) |r| {
            if (r.base_pc < end) return error.Overlap;
            end = try std.math.add(u64, r.base_pc, r.size);
            try r.map.check();
            for (r.map.rows) |row| if (row.file_id >= files.len or row.pc_off >= r.size) return error.InvalidRow;
        }
        return .{ .files = files, .ranges = ranges };
    }

    pub fn symbolize(idx: SidecarIndex, pc: u64) ?SourceLoc {
        const r = idx.ranges[floor(idx.ranges, "base_pc", pc) orelse return null];
        const off = pc - r.base_pc;
        if (off >= r.size) return null;
        const row = r.map.rows[floor(r.map.rows, "pc_off", off) orelse return null];
        return .{ .file = idx.files[row.file_id], .fn_name = r.map.name, .line = row.line, .col = row.col };
    }
};

fn zstr(w: *W, s: B) !void {
    try w.writeAll(s);
    try w.writeByte(0);
}
fn patch(bytes: []u8, n: usize) !void {
    if (n >= 0xfffffff0) return error.Dwarf32Overflow;
    std.mem.writeInt(u32, bytes[0..4], @intCast(n), .little);
}

pub fn emitDwarf5LineProgram(a: A, idx: SidecarIndex) ![]u8 {
    var out = W.Allocating.init(a);
    defer out.deinit();
    const w = &out.writer;
    // DWARF32 length, version, address/segment widths, header length.
    try w.writeAll(&.{ 0, 0, 0, 0, 5, 0, 8, 0, 0, 0, 0, 0 });
    try w.writeAll(&.{ 1, 1, 1, 251, 14, 13, 0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1 });
    // DW_LNCT_path / DW_FORM_string in both zero-based tables.
    try w.writeAll(&.{ 1, 1, 8, 1, '.', 0, 1, 1, 8 });
    try w.writeLeb128(idx.files.len);
    for (idx.files) |f| try zstr(w, f);
    try patch(out.written()[8..], w.end - 12);
    for (idx.ranges) |r| {
        try w.writeAll(&.{ 0, 9, 2 });
        try w.writeInt(u64, r.base_pc, .little);
        var pc: u32 = 0;
        var line: i64 = 1;
        for (r.map.rows) |row| {
            try w.writeByte(4);
            try w.writeLeb128(row.file_id);
            try w.writeByte(5);
            try w.writeLeb128(row.col);
            try w.writeByte(2);
            try w.writeLeb128(row.pc_off - pc);
            try w.writeByte(3);
            try w.writeLeb128(row.line - line);
            try w.writeByte(1);
            pc = row.pc_off;
            line = row.line;
        }
        try w.writeByte(2);
        try w.writeLeb128(r.size - pc);
        try w.writeAll(&.{ 0, 1, 1 });
    }
    try patch(out.written(), w.end - 4);
    return out.toOwnedSlice();
}

// CU(name, stmt_list, low_pc, high_pc), subprogram(name, low_pc, high_pc).
const abbreviations = &[_]u8{
    1, 0x11, 1, 3, 8, 0x10, 0x17, 0x11, 1, 0x12, 1, 0, 0,
    2, 0x2e, 0, 3, 8, 0x11, 1,    0x12, 1, 0,    0, 0,
};
pub const Sections = struct { line: []u8, info: []u8, abbrev: B };

/// ELF section payloads in .debug_line, .debug_info, .debug_abbrev order.
pub fn emitDwarf5Sidecar(a: A, idx: SidecarIndex) !Sections {
    if (idx.ranges.len == 0) return error.EmptyIndex;
    var out = W.Allocating.init(a);
    defer out.deinit();
    const w = &out.writer;
    try w.writeAll(&.{ 0, 0, 0, 0, 5, 0, 1, 8, 0, 0, 0, 0, 1 });
    try zstr(w, idx.files[0]);
    try w.writeInt(u32, 0, .little);
    const last = idx.ranges[idx.ranges.len - 1];
    try w.writeInt(u64, idx.ranges[0].base_pc, .little);
    try w.writeInt(u64, last.base_pc + last.size, .little);
    for (idx.ranges) |r| {
        try w.writeByte(2);
        try zstr(w, r.map.name);
        try w.writeInt(u64, r.base_pc, .little);
        try w.writeInt(u64, r.base_pc + r.size, .little);
    }
    try w.writeByte(0);
    try patch(out.written(), w.end - 4);
    const line = try emitDwarf5LineProgram(a, idx);
    errdefer a.free(line);
    return .{ .line = line, .info = try out.toOwnedSlice(), .abbrev = abbreviations };
}

fn fixedName(w: *W, name: B) !void {
    try w.writeAll(name);
    try w.splatByteAll(0, 16 - name.len);
}

/// Apple Silicon MH_DSYM payload for Contents/Resources/DWARF/<executable>.
pub fn emitDsymMacho(a: A, uuid: [16]u8, idx: SidecarIndex) ![]u8 {
    const d = try emitDwarf5Sidecar(a, idx);
    defer a.free(d.line);
    defer a.free(d.info);
    const parts = [_]B{ d.line, d.info, d.abbrev };
    const seg = 72 + 80 * parts.len;
    const start = 32 + 24 + seg;
    const size = d.line.len + d.info.len + d.abbrev.len;
    if (size > 0xffffffff - start) return error.Dwarf32Overflow;
    const bytes = try a.alloc(u8, start + size);
    errdefer a.free(bytes);
    var w = W.fixed(bytes);
    for ([_]u32{ 0xfeedfacf, 0x0100000c, 0, 10, 2, 24 + seg, 0, 0, 0x1b, 24 }) |v| try w.writeInt(u32, v, .little);
    try w.writeAll(&uuid);
    try w.writeInt(u32, 0x19, .little);
    try w.writeInt(u32, seg, .little);
    try fixedName(&w, "__DWARF");
    for ([_]u64{ 0, size, start, size }) |v| try w.writeInt(u64, v, .little);
    for ([_]u32{ 1, 1, parts.len, 0 }) |v| try w.writeInt(u32, v, .little);
    var off: usize = 0;
    for (parts, [_]B{ "__debug_line", "__debug_info", "__debug_abbrev" }) |part, name| {
        try fixedName(&w, name);
        try fixedName(&w, "__DWARF");
        try w.writeInt(u64, off, .little);
        try w.writeInt(u64, part.len, .little);
        try w.writeInt(u32, @intCast(start + off), .little);
        try w.splatByteAll(0, 12);
        try w.writeInt(u32, 0x02000000, .little);
        try w.splatByteAll(0, 12);
        off += part.len;
    }
    for (parts) |part| try w.writeAll(part);
    return bytes;
}
