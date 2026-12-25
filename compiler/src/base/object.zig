//! Bounded reads of native objects. Listing ELF names needs no interpretation of relocations.
const std = @import("std");
const A = std.mem.Allocator;
const S = []const u8;
const mem = std.mem;

pub const Error = error{
    OutOfMemory,
    InvalidObject,
    GapObjectFormat,
    GapObjectMachine,
    GapObjectSection,
    GapObjectRelocation,
    GapObjectSymbol,
};
pub const Machine = enum { aarch64, x86_64 };

/// What a refusal is about.
pub const Fault = struct { a: A, text: S = "" };

pub const Reader = struct {
    a: A,
    b: S,
    fault: *Fault,

    pub fn refuse(r: Reader, err: Error, comptime form: S, args: anytype) Error {
        r.fault.text = try std.fmt.allocPrint(r.fault.a, form, args);
        return err;
    }

    pub fn span(r: Reader, at: u64, len: u64) Error!S {
        if (at > r.b.len or len > r.b.len - at) return error.InvalidObject;
        return r.b[@intCast(at)..][0..@intCast(len)];
    }

    pub fn int(r: Reader, comptime T: type, at: u64) Error!T {
        return mem.readInt(T, (try r.span(at, @sizeOf(T)))[0..@sizeOf(T)], .little);
    }

    /// The rows of a table exist, so that a wrong count allocates nothing.
    pub fn rows(r: Reader, at: u64, count: u64, size: u64) Error!usize {
        _ = try r.span(at, std.math.mul(u64, count, size) catch return error.InvalidObject);
        return @intCast(count);
    }

    pub fn text(r: Reader, table: S, at: u64) Error!S {
        _ = r;
        if (at >= table.len) return error.InvalidObject;
        const rest = table[@intCast(at)..];
        return rest[0 .. mem.findScalar(u8, rest, 0) orelse return error.InvalidObject];
    }
};

const Header = struct { name: u32, kind: u32, flags: u64, at: u64, size: u64, link: u32, info: u32, alignment: u64 };

pub const Elf = struct {
    machine: Machine,
    heads: []const Header = &.{},
    names: S = "",
    texts: S = "",
    at: u64 = 0,
    count: usize = 0,

    pub const Symbol = struct { name: S, info: std.elf.Elf64.Sym.Info, home: u16, value: u64, size: u64 };

    pub fn symbol(t: Elf, r: Reader, i: usize) Error!Symbol {
        std.debug.assert(i < t.count);
        const at = t.at + 24 * i;
        const home = try r.int(u16, at + 6);
        const value = try r.int(u64, at + 8);
        const name = try r.text(t.texts, try r.int(u32, at));
        switch (home) {
            std.elf.SHN_UNDEF, std.elf.SHN_ABS, std.elf.SHN_COMMON => {},
            else => {
                if (home >= t.heads.len) return r.refuse(error.GapObjectSymbol, "{s} in section {x}", .{ name, home });
                if (value > t.heads[home].size) return error.InvalidObject;
            },
        }
        return .{
            .name = name,
            .info = @bitCast(try r.int(u8, at + 4)),
            .home = home,
            .value = value,
            .size = try r.int(u64, at + 16),
        };
    }
};

pub fn elf(r: Reader) Error!Elf {
    std.debug.assert(mem.startsWith(u8, r.b, std.elf.MAGIC));
    if (!mem.eql(u8, try r.span(4, 2), "\x02\x01")) {
        return r.refuse(error.GapObjectFormat, "ELF of 32 bits or with the high byte first", .{});
    }
    const machine: Machine = switch (try r.int(u16, 18)) {
        183 => .aarch64,
        62 => .x86_64,
        else => |n| return r.refuse(error.GapObjectMachine, "ELF {d}", .{n}),
    };
    if (try r.int(u16, 16) != 1) return r.refuse(error.GapObjectFormat, "an ELF file that is already linked", .{});
    const headers = try r.int(u64, 40);
    if (headers > r.b.len) return error.InvalidObject;
    if (headers == 0) return .{ .machine = machine };
    if (try r.int(u16, 58) != 64) return error.InvalidObject;
    // A count or a number that does not fit its field is in the first header.
    const first: u64 = try r.int(u16, 60);
    const heads = try r.a.alloc(
        Header,
        try r.rows(headers, if (first != 0) first else try r.int(u64, headers + 32), 64),
    );
    errdefer r.a.free(heads);
    for (heads, 0..) |*h, i| {
        const at = headers + 64 * i;
        h.* = .{
            .name = try r.int(u32, at),
            .kind = try r.int(u32, at + 4),
            .flags = try r.int(u64, at + 8),
            .at = try r.int(u64, at + 24),
            .size = try r.int(u64, at + 32),
            .link = try r.int(u32, at + 40),
            .info = try r.int(u32, at + 44),
            .alignment = try r.int(u64, at + 48),
        };
    }
    if (heads.len == 0) return error.InvalidObject;
    const named: u32 = try r.int(u16, 62);
    const strings = if (named == 0xFFFF) heads[0].link else named;
    if (strings >= heads.len) return error.InvalidObject;
    const names = try r.span(heads[strings].at, heads[strings].size);

    var tables: Elf = .{ .machine = machine, .heads = heads, .names = names };
    for (heads) |h| {
        if (h.kind == 2) {
            if (tables.count != 0 or h.link >= heads.len) return error.InvalidObject;
            tables.texts = try r.span(heads[h.link].at, heads[h.link].size);
            if (h.size % 24 != 0) return error.InvalidObject;
            tables.at = h.at;
            tables.count = try r.rows(h.at, h.size / 24, 24);
        }
    }
    return tables;
}
