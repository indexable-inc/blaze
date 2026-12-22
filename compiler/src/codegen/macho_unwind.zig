//! `__unwind_info`: how macOS finds the entry of a frame in `__eh_frame`. Its own short codes for frames cannot
//! say where ours keep their registers, so every one says "see `__eh_frame`", with the place of the entry.
const std = @import("std");
const wire = @import("macho_layout.zig");
const Tables = @import("unwind_tables.zig").Tables;

const header_size = 28;
const index_size = 12;
const page_header = 8;
const row_size = 8;
/// A page of rows then takes 4 KiB, as the system's linker makes them.
const page_rows = 511;
const REGULAR_PAGE = 2;
const ARM64_MODE_DWARF: u32 = 0x0300_0000;

/// A row counts until the next one, so a stretch of functions without frames takes one.
const Rows = struct {
    entries: []const Tables.Entry,
    next_: usize = 0,
    bare: bool = false,

    fn next(r: *Rows) ?Tables.Entry {
        while (r.next_ < r.entries.len) {
            const e = r.entries[r.next_];
            r.next_ += 1;
            // An empty function starts where the one behind it does.
            if (r.next_ < r.entries.len and r.entries[r.next_].function == e.function) continue;
            const bare = e.at == null;
            defer r.bare = bare;
            if (bare and r.bare) continue;
            return e;
        }
        return null;
    }
};

fn count(tables: *const Tables) usize {
    var rows: Rows = .{ .entries = tables.entries };
    var n: usize = 0;
    while (rows.next()) |_| n += 1;
    return n;
}

pub fn size(tables: *const Tables) u64 {
    if (tables.len == 0) return 0;
    const n = count(tables);
    const pages = std.math.divCeil(usize, n, page_rows) catch unreachable;
    return header_size + (pages + 1) * index_size + pages * page_header + n * row_size;
}

/// `code` is where the image that holds the functions starts, from the Mach-O header, and `end` where they end.
pub fn write(tables: *const Tables, out: []u8, code: u32, end: u32) void {
    if (tables.len == 0) return;
    const n = count(tables);
    const pages: u32 = @intCast(std.math.divCeil(usize, n, page_rows) catch unreachable);
    var index: wire.Writer = .{ .buf = out };
    // Version, no shared codes, no personalities (each entry of `__eh_frame` names its own), then the index.
    for ([_]u32{ 1, header_size, 0, header_size, 0, header_size, pages + 1 }) |v| index.u32Le(v);
    const first = header_size + (pages + 1) * index_size;
    var w: wire.Writer = .{ .buf = out, .pos = first };
    var rows: Rows = .{ .entries = tables.entries };
    var left = n;
    var previous: u32 = 0;
    for (0..pages) |_| {
        const here: u32 = @intCast(@min(left, page_rows));
        left -= here;
        const page: u32 = @intCast(w.pos);
        w.u32Le(REGULAR_PAGE);
        w.u16Le(page_header);
        w.u16Le(@intCast(here));
        for (0..here) |k| {
            const row = rows.next().?;
            // The system searches by halves.
            std.debug.assert(row.function >= previous);
            previous = row.function;
            if (k == 0) for ([_]u32{ code + row.function, page, first }) |v| index.u32Le(v);
            w.u32Le(code + row.function);
            // A place that does not fit is a hint of 0: the system then looks through all entries.
            w.u32Le(if (row.at) |at| ARM64_MODE_DWARF | (std.math.cast(u24, at) orelse 0) else 0);
        }
    }
    for ([_]u32{ end, 0, first }) |v| index.u32Le(v);
    std.debug.assert(index.pos == first and w.pos == out.len);
}
