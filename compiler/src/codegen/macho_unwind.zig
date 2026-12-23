//! `__unwind_info`: how macOS finds what it needs to leave a function. One word for each says which registers it saved,
//! as `unwind_tables.zig` makes it, or that the entry is in `__eh_frame`, and where. The call sites of a function with
//! landing pads have a list of their own, and the word then says which function to ask about them.
const std = @import("std");
const wire = @import("macho_layout.zig");
const Tables = @import("unwind_tables.zig").Tables;

const header_size = 28;
const index_size = 12;
const page_header = 8;
const row_size = 8;
const sites_size = 8;
/// A page of rows then takes 4 KiB, as the system's linker makes them.
const page_rows = 511;
const REGULAR_PAGE = 2;
const ARM64_MODE_DWARF: u32 = 0x0300_0000;
const HAS_LSDA: u32 = 0x4000_0000;
/// Personalities have two bits, and count from 1.
const FIRST_PERSONALITY: u32 = 1 << 28;

/// A row counts until the next one, so a stretch of functions that look the same takes one. The system finds call
/// sites by the start of the function that the row says, so a function with some has a row of its own.
const Rows = struct {
    entries: []const Tables.Entry,
    next_: usize = 0,
    previous: ?u32 = null,

    const Row = struct { function: u32, word: u32, sites: ?u32 };

    fn next(r: *Rows) ?Row {
        while (r.next_ < r.entries.len) {
            const e = r.entries[r.next_];
            r.next_ += 1;
            // An empty function starts where the one behind it does.
            if (r.next_ < r.entries.len and r.entries[r.next_].function == e.function) continue;
            const word = wordOf(e);
            const same = r.previous != null and r.previous.? == word and e.at == null and e.sites == null;
            r.previous = word;
            if (!same) return .{ .function = e.function, .word = word, .sites = e.sites };
        }
        return null;
    }

    fn wordOf(e: Tables.Entry) u32 {
        // A place that does not fit is a hint of 0: the system then looks through all entries.
        if (e.at) |at| return ARM64_MODE_DWARF | (std.math.cast(u24, at) orelse 0);
        return e.word | if (e.sites != null) HAS_LSDA | FIRST_PERSONALITY else 0;
    }
};

const Counts = struct {
    rows: usize = 0,
    sites: usize = 0,

    fn of(tables: *const Tables) Counts {
        var rows: Rows = .{ .entries = tables.entries };
        var n: Counts = .{};
        while (rows.next()) |row| {
            n.rows += 1;
            n.sites += @intFromBool(row.sites != null);
        }
        return n;
    }
    fn pages(n: Counts) usize {
        return std.math.divCeil(usize, n.rows, page_rows) catch unreachable;
    }
};

pub fn size(tables: *const Tables) u64 {
    if (tables.entries.len == 0) return 0;
    const n: Counts = .of(tables);
    return header_size + @as(u64, if (tables.personality != null) 4 else 0) + (n.pages() + 1) * index_size + n.sites * sites_size + n.pages() * page_header + n.rows * row_size;
}

/// All from the Mach-O header.
pub const Place = struct {
    /// Where the image that holds the functions starts.
    code: u32,
    /// Where the functions end.
    end: u32,
    /// Where the address of the function lies that landing pads ask.
    personality: u32 = 0,
};

pub fn write(tables: *const Tables, out: []u8, place: Place) void {
    if (tables.entries.len == 0) return;
    const n: Counts = .of(tables);
    const pages: u32 = @intCast(n.pages());
    const personalities: u32 = @intFromBool(tables.personality != null);
    const index_at = header_size + 4 * personalities;
    var index: wire.Writer = .{ .buf = out };
    // Version, no shared codes, the personalities, then the index.
    for ([_]u32{ 1, header_size, 0, header_size, personalities, index_at, pages + 1 }) |v| index.u32Le(v);
    if (personalities != 0) index.u32Le(place.personality);
    var sites: wire.Writer = .{ .buf = out, .pos = index_at + (pages + 1) * index_size };
    const first = sites.pos + n.sites * sites_size;
    var w: wire.Writer = .{ .buf = out, .pos = first };
    var rows: Rows = .{ .entries = tables.entries };
    var left = n.rows;
    var previous: u32 = 0;
    for (0..pages) |_| {
        const here: u32 = @intCast(@min(left, page_rows));
        left -= here;
        const page: u32 = @intCast(w.pos);
        const page_sites: u32 = @intCast(sites.pos);
        w.u32Le(REGULAR_PAGE);
        w.u16Le(page_header);
        w.u16Le(@intCast(here));
        for (0..here) |k| {
            const row = rows.next().?;
            // The system searches by halves.
            std.debug.assert(row.function >= previous);
            previous = row.function;
            if (k == 0) for ([_]u32{ place.code + row.function, page, page_sites }) |v| index.u32Le(v);
            w.u32Le(place.code + row.function);
            w.u32Le(row.word);
            if (row.sites) |at| for ([_]u32{ place.code + row.function, place.code + at }) |v| sites.u32Le(v);
        }
    }
    for ([_]u32{ place.end, 0, @intCast(sites.pos) }) |v| index.u32Le(v);
    std.debug.assert(index.pos == index_at + (pages + 1) * index_size and sites.pos == first and w.pos == out.len);
}
