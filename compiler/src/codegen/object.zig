//! Reads what a C compiler or an assembler wrote: relocatable Mach-O and ELF files, and archives of them. Both
//! formats come out as the same rows, and an archive is read for its names before any of its files is read whole.
//! Whatever the image could not hold as written is refused, with the section, symbol or number in `Fault.text`.
const std = @import("std");
const A = std.mem.Allocator;
const S = []const u8;

pub const Error = error{ OutOfMemory, InvalidObject, GapObjectFormat, GapObjectMachine, GapObjectSection, GapObjectRelocation, GapObjectSymbol };
pub const Machine = enum { aarch64, x86_64 };
pub const Format = enum { macho, elf };

pub const Object = struct {
    format: Format,
    machine: Machine,
    sections: []const Section,
    symbols: []const Symbol,
};

pub const Section = struct {
    name: S,
    kind: Kind,
    /// Empty for `zero`.
    bytes: S = "",
    size: u64 = 0,
    alignment: u32 = 1,
    relocations: []const Relocation = &.{},
    /// Its address in the file, from which a Mach-O symbol or an address that needs no symbol counts.
    address: u64 = 0,

    pub const Kind = enum {
        code,
        /// Nothing writes to it, the loader neither.
        constant,
        data,
        /// Addresses of functions to call before `main`, one after the other.
        start,
        zero,
        /// For debuggers and unwinders. A C function has no landing pad, and a panic that meets one without a row
        /// in the unwind table ends the process, as it does at any `extern "C"` function.
        ignored,
    };
};

pub const Symbol = struct {
    name: S,
    place: union(enum) {
        /// Null at run time if it is `weak` and nothing defines it.
        undefined: struct { weak: bool },
        section: struct { index: u32, offset: u64 },
        /// Zeros, as many as the largest of its name.
        common: struct { size: u64, alignment: u32 },
        absolute: u64,
    },
    /// Whether other files can name it.
    global: bool,
    /// Whether another definition may stand beside it, and wins if that one is not weak.
    weak: bool = false,
};

pub const Relocation = struct {
    at: u32,
    kind: Kind,
    target: Target,
    addend: i64 = 0,

    pub const Target = union(enum) { symbol: u32, section: struct { index: u32, offset: u64 } };
    pub const Kind = union(enum) {
        /// The distance in a `bl` or `b`.
        branch,
        /// Half of an address: the `adrp`, and the instruction with the low twelve bits.
        page,
        low,
        /// The same for a slot that holds the address.
        slot_page,
        slot_low,
        /// Eight bytes.
        pointer,
        /// The distance from the field itself, in so many bytes.
        distance: u8,
        /// The distance from the field to a slot that holds the address, in four bytes.
        slot_distance,
        /// The distance from another place, in so many bytes.
        difference: struct { from: Target, width: u8 },
    };
};

/// What a refusal is about.
pub const Fault = struct { a: A, text: S = "" };

const Reader = struct {
    a: A,
    b: S,
    fault: *Fault,

    fn refuse(r: Reader, err: Error, comptime form: S, args: anytype) Error {
        r.fault.text = try std.fmt.allocPrint(r.fault.a, form, args);
        return err;
    }
    fn span(r: Reader, at: u64, len: u64) Error!S {
        if (at > r.b.len or len > r.b.len - at) return error.InvalidObject;
        return r.b[@intCast(at)..][0..@intCast(len)];
    }
    fn int(r: Reader, comptime T: type, at: u64) Error!T {
        return std.mem.readInt(T, (try r.span(at, @sizeOf(T)))[0..@sizeOf(T)], .little);
    }
    /// The rows of a table exist, so that a wrong count allocates nothing.
    fn rows(r: Reader, at: u64, count: u64, size: u64) Error!usize {
        _ = try r.span(at, std.math.mul(u64, count, size) catch return error.InvalidObject);
        return @intCast(count);
    }
    fn text(r: Reader, table: S, at: u64) Error!S {
        _ = r;
        if (at >= table.len) return error.InvalidObject;
        const rest = table[@intCast(at)..];
        return rest[0 .. std.mem.findScalar(u8, rest, 0) orelse return error.InvalidObject];
    }
};

fn alignment(shift: u64) Error!u32 {
    if (shift > 12) return error.InvalidObject;
    return @as(u32, 1) << @intCast(shift);
}

pub fn isObject(b: S) bool {
    return std.mem.startsWith(u8, b, "\xcf\xfa\xed\xfe") or std.mem.startsWith(u8, b, "\x7fELF");
}

/// The symbols, and the sections too if `whole`. Names and bytes borrow `b`.
pub fn read(a: A, b: S, whole: bool, fault: *Fault) Error!Object {
    const r: Reader = .{ .a = a, .b = b, .fault = fault };
    if (std.mem.startsWith(u8, b, "\xcf\xfa\xed\xfe")) return macho(r, whole);
    if (std.mem.startsWith(u8, b, "\x7fELF")) return elf(r, whole);
    return r.refuse(error.GapObjectFormat, "a file that starts with {x}", .{b[0..@min(b.len, 4)]});
}

const mach = struct {
    const Row = struct { segment: S, name: S, address: u64, size: u64, offset: u32, shift: u32, relocations: u32, count: u32, flags: u32 };

    fn row(r: Reader, at: u64) Error!Row {
        return .{
            .name = std.mem.sliceTo(try r.span(at, 16), 0),
            .segment = std.mem.sliceTo(try r.span(at + 16, 16), 0),
            .address = try r.int(u64, at + 32),
            .size = try r.int(u64, at + 40),
            .offset = try r.int(u32, at + 48),
            .shift = try r.int(u32, at + 52),
            .relocations = try r.int(u32, at + 56),
            .count = try r.int(u32, at + 60),
            .flags = try r.int(u32, at + 64),
        };
    }

    fn kind(r: Reader, s: Row) Error!Section.Kind {
        const is = std.mem.eql;
        if (is(u8, s.segment, "__DWARF") or is(u8, s.segment, "__LD") or is(u8, s.segment, "__LLVM") or is(u8, s.name, "__eh_frame")) return .ignored;
        // Something in the file catches exceptions, and would never be asked.
        const refused = is(u8, s.name, "__gcc_except_tab");
        if (!refused) switch (s.flags & 0xFF) {
            // Regular, literals of each size, pointers to literals, and what a linker may merge.
            0, 2, 3, 4, 5, 11, 14 => {
                if (s.flags & 0x8000_0400 != 0) return .code;
                if (is(u8, s.segment, "__TEXT")) return .constant;
                // Apple's runtime for Objective-C would have to find them.
                if ((is(u8, s.segment, "__DATA") or is(u8, s.segment, "__DATA_CONST")) and !std.mem.startsWith(u8, s.name, "__objc_")) return .data;
            },
            1 => return .zero,
            9 => return .start,
            else => {},
        };
        return r.refuse(error.GapObjectSection, "{s},{s} of kind {x}", .{ s.segment, s.name, s.flags & 0xFF });
    }
};

fn macho(r: Reader, whole: bool) Error!Object {
    const machine: Machine = switch (try r.int(u32, 4)) {
        0x0100_000C => .aarch64,
        0x0100_0007 => .x86_64,
        else => |n| return r.refuse(error.GapObjectMachine, "Mach-O {x}", .{n}),
    };
    if (try r.int(u32, 12) != 1) return r.refuse(error.GapObjectFormat, "a Mach-O file that is already linked", .{});
    var table: ?struct { at: u64, count: u32, names: S } = null;
    var found: std.ArrayList(mach.Row) = .empty;
    defer found.deinit(r.a);
    var at: u64 = 32;
    for (0..try r.int(u32, 16)) |_| {
        const command = try r.int(u32, at);
        const size = try r.int(u32, at + 4);
        if (size < 8) return error.InvalidObject;
        switch (command) {
            0x19 => for (0..try r.rows(at + 72, try r.int(u32, at + 64), 80)) |i| try found.append(r.a, try mach.row(r, at + 72 + 80 * i)),
            0x2 => {
                if (table != null) return error.InvalidObject;
                table = .{ .at = try r.int(u32, at + 8), .count = try r.int(u32, at + 12), .names = try r.span(try r.int(u32, at + 16), try r.int(u32, at + 20)) };
            },
            else => {},
        }
        at += size;
    }

    var symbols: []Symbol = &.{};
    if (table) |t| {
        symbols = try r.a.alloc(Symbol, try r.rows(t.at, t.count, 16));
        for (symbols, 0..) |*s, i| {
            const row = t.at + 16 * i;
            const kind = try r.int(u8, row + 4);
            const section = try r.int(u8, row + 5);
            const flags = try r.int(u16, row + 6);
            const value = try r.int(u64, row + 8);
            // The empty name may lie past the end of an empty table.
            const start = try r.int(u32, row);
            const name = if (start == 0) "" else try r.text(t.names, start);
            // What a debugger reads has no place.
            if (kind & 0xE0 != 0) {
                s.* = .{ .name = name, .place = .{ .absolute = value }, .global = false };
                continue;
            }
            s.* = .{ .name = name, .global = kind & 1 != 0, .weak = flags & 0x80 != 0, .place = switch (kind & 0x0E) {
                0 => if (kind & 1 != 0 and value != 0) .{ .common = .{ .size = value, .alignment = try alignment(flags >> 8 & 0xF) } } else .{ .undefined = .{ .weak = flags & 0x40 != 0 } },
                2 => .{ .absolute = value },
                0xE => blk: {
                    if (section == 0 or section > found.items.len) return error.InvalidObject;
                    const home = found.items[section - 1];
                    if (value < home.address or value - home.address > home.size) return error.InvalidObject;
                    break :blk .{ .section = .{ .index = section - 1, .offset = value - home.address } };
                },
                else => return r.refuse(error.GapObjectSymbol, "{s} of kind {x}", .{ name, kind }),
            } };
        }
    }
    const sections = try r.a.alloc(Section, if (whole) found.items.len else 0);
    for (sections, found.items[0..sections.len]) |*to, s| {
        const kind = try mach.kind(r, s);
        to.* = .{ .name = s.name, .kind = kind, .size = s.size, .alignment = if (kind == .ignored) 1 else try alignment(s.shift), .address = s.address };
        if (kind == .ignored) continue;
        if (kind != .zero) to.bytes = try r.span(s.offset, s.size);
    }
    // An address without a symbol names its section, so that all of them have to be there.
    for (sections, found.items[0..sections.len]) |*to, s| if (to.kind != .ignored) {
        if (s.count != 0 and machine != .aarch64) return r.refuse(error.GapObjectMachine, "relocations of Mach-O for x86-64", .{});
        to.relocations = try machoRelocations(r, sections, symbols, to.*, s.relocations, s.count);
    };
    return .{ .format = .macho, .machine = machine, .sections = sections, .symbols = symbols };
}

fn machoRelocations(r: Reader, sections: []const Section, symbols: []const Symbol, home: Section, start: u32, count: u32) Error![]const Relocation {
    const n = try r.rows(start, count, 8);
    var out: std.ArrayList(Relocation) = try .initCapacity(r.a, n);
    var addend: ?i64 = null;
    var from: ?struct { target: Relocation.Target, at: u32 } = null;
    for (0..n) |i| {
        const at = try r.int(u32, start + 8 * i);
        const word = try r.int(u32, start + 8 * i + 4);
        const number: u32 = word & 0xFF_FFFF;
        const kind = word >> 28;
        const width = @as(u8, 1) << @intCast(word >> 25 & 3);
        // This one is a number, not a place.
        if (kind == 10) {
            addend = @as(i24, @bitCast(@as(u24, @intCast(number))));
            continue;
        }
        if (at > home.bytes.len or width > home.bytes.len - at) return error.InvalidObject;
        const field = home.bytes[at..];
        const held: i64 = switch (kind) {
            0, 1 => switch (width) {
                4 => std.mem.readInt(i32, field[0..4], .little),
                8 => std.mem.readInt(i64, field[0..8], .little),
                else => return r.refuse(error.GapObjectRelocation, "an address of {d} bytes in {s}", .{ width, home.name }),
            },
            else => 0,
        };
        var target: Relocation.Target = undefined;
        var more: i64 = addend orelse 0;
        if (word >> 27 & 1 != 0) {
            if (number >= symbols.len) return error.InvalidObject;
            target = .{ .symbol = number };
            if (kind == 0) more = held;
        } else {
            if (number == 0 or number > sections.len) return error.InvalidObject;
            // The field holds the address, and the other section says only whose it is.
            target = .{ .section = .{ .index = number - 1, .offset = 0 } };
            if (kind > 1) return r.refuse(error.GapObjectRelocation, "kind {d} without a symbol in {s}", .{ kind, home.name });
            if (kind == 0) more = held -% @as(i64, @bitCast(sections[number - 1].address));
            if (kind == 1) return r.refuse(error.GapObjectRelocation, "a difference without a symbol in {s}", .{home.name});
        }
        const made: Relocation.Kind = switch (kind) {
            0 => if (from) |f| blk: {
                if (f.at != at) return error.InvalidObject;
                from = null;
                break :blk .{ .difference = .{ .from = f.target, .width = width } };
            } else if (width == 8) .pointer else return r.refuse(error.GapObjectRelocation, "an address of {d} bytes in {s}", .{ width, home.name }),
            1 => {
                if (from != null) return error.InvalidObject;
                from = .{ .target = target, .at = at };
                continue;
            },
            2 => .branch,
            3 => .page,
            4 => .low,
            5 => .slot_page,
            6 => .slot_low,
            else => return r.refuse(error.GapObjectRelocation, "kind {d} in {s}", .{ kind, home.name }),
        };
        if (kind != 0 and width != 4) return error.InvalidObject;
        addend = null;
        out.appendAssumeCapacity(.{ .at = at, .kind = made, .target = target, .addend = more });
    }
    if (from != null or addend != null) return error.InvalidObject;
    return out.items;
}

fn elf(r: Reader, whole: bool) Error!Object {
    if (!std.mem.eql(u8, try r.span(4, 2), "\x02\x01")) return r.refuse(error.GapObjectFormat, "ELF of 32 bits or with the high byte first", .{});
    const machine: Machine = switch (try r.int(u16, 18)) {
        183 => .aarch64,
        62 => .x86_64,
        else => |n| return r.refuse(error.GapObjectMachine, "ELF {d}", .{n}),
    };
    if (try r.int(u16, 16) != 1) return r.refuse(error.GapObjectFormat, "an ELF file that is already linked", .{});
    const headers = try r.int(u64, 40);
    if (headers == 0) return .{ .format = .elf, .machine = machine, .sections = &.{}, .symbols = &.{} };
    if (try r.int(u16, 58) != 64) return error.InvalidObject;
    const Header = struct { name: u32, kind: u32, flags: u64, at: u64, size: u64, link: u32, info: u32, alignment: u64 };
    // A count or a number that does not fit its field is in the first header.
    const first: u64 = try r.int(u16, 60);
    const heads = try r.a.alloc(Header, try r.rows(headers, if (first != 0) first else try r.int(u64, headers + 32), 64));
    defer r.a.free(heads);
    for (heads, 0..) |*h, i| {
        const at = headers + 64 * i;
        h.* = .{ .name = try r.int(u32, at), .kind = try r.int(u32, at + 4), .flags = try r.int(u64, at + 8), .at = try r.int(u64, at + 24), .size = try r.int(u64, at + 32), .link = try r.int(u32, at + 40), .info = try r.int(u32, at + 44), .alignment = try r.int(u64, at + 48) };
    }
    if (heads.len == 0) return error.InvalidObject;
    const named: u32 = try r.int(u16, 62);
    const strings = if (named == 0xFFFF) heads[0].link else named;
    if (strings >= heads.len) return error.InvalidObject;
    const names = try r.span(heads[strings].at, heads[strings].size);

    var symbols: []Symbol = &.{};
    for (heads) |h| if (h.kind == 2) {
        if (symbols.len != 0 or h.link >= heads.len) return error.InvalidObject;
        const texts = try r.span(heads[h.link].at, heads[h.link].size);
        symbols = try r.a.alloc(Symbol, try r.rows(h.at, h.size / 24, 24));
        for (symbols, 0..) |*s, i| {
            const at = h.at + 24 * i;
            const info = try r.int(u8, at + 4);
            const home: u32 = try r.int(u16, at + 6);
            const value = try r.int(u64, at + 8);
            const name = try r.text(texts, try r.int(u32, at));
            const bind = info >> 4;
            if (info & 0xF == 6 or info & 0xF == 10) return r.refuse(error.GapObjectSymbol, "{s}, which is {s}", .{ name, if (info & 0xF == 6) "one for each thread" else "chosen at run time" });
            s.* = .{ .name = name, .global = bind != 0, .weak = bind == 2, .place = switch (home) {
                0 => .{ .undefined = .{ .weak = bind == 2 } },
                0xFFF1 => .{ .absolute = value },
                0xFFF2 => .{ .common = .{ .size = try r.int(u64, at + 16), .alignment = if (value <= 4096 and std.math.isPowerOfTwo(value)) @intCast(value) else return error.InvalidObject } },
                else => blk: {
                    if (home >= heads.len) return r.refuse(error.GapObjectSymbol, "{s} in section {x}", .{ name, home });
                    if (value > heads[home].size) return error.InvalidObject;
                    break :blk .{ .section = .{ .index = home, .offset = value } };
                },
            } };
        }
    };
    const sections = try r.a.alloc(Section, if (whole) heads.len else 0);
    for (sections, heads[0..sections.len]) |*to, h| {
        const name = try r.text(names, h.name);
        // Not in memory: names, symbols, relocations, debug data. The rest of what is there is by its flags.
        const kind: Section.Kind = if (h.flags & 2 == 0 or std.mem.eql(u8, name, ".eh_frame")) .ignored else if (h.flags & 0x400 != 0 or std.mem.eql(u8, name, ".gcc_except_table"))
            return r.refuse(error.GapObjectSection, "{s}", .{name})
        else switch (h.kind) {
            1 => if (h.flags & 4 != 0) .code else if (h.flags & 1 != 0) .data else .constant,
            8 => .zero,
            // One with a priority has it in its name, and the linker sorts them.
            14 => if (std.mem.eql(u8, name, ".init_array")) .start else return r.refuse(error.GapObjectSection, "{s}", .{name}),
            // Notes, and what x86-64 may mark the unwind table with.
            7, 0x7000_0001 => .ignored,
            else => return r.refuse(error.GapObjectSection, "{s} of kind {x}", .{ name, h.kind }),
        };
        to.* = .{ .name = name, .kind = kind };
        if (kind == .ignored) continue;
        const wanted = @max(1, h.alignment);
        if (wanted > 4096 or !std.math.isPowerOfTwo(wanted)) return error.InvalidObject;
        to.size = h.size;
        to.alignment = @intCast(wanted);
        if (kind != .zero) to.bytes = try r.span(h.at, h.size);
    }
    if (whole) for (heads) |h| switch (h.kind) {
        4 => {
            if (h.info >= sections.len) return error.InvalidObject;
            const home = &sections[h.info];
            if (home.kind == .ignored) continue;
            if (home.relocations.len != 0) return error.InvalidObject;
            const list = try r.a.alloc(Relocation, try r.rows(h.at, h.size / 24, 24));
            for (list, 0..) |*to, i| {
                const at = h.at + 24 * i;
                const place = try r.int(u64, at);
                const symbol = try r.int(u32, at + 12);
                const number = try r.int(u32, at + 8);
                if (symbol >= symbols.len) return error.InvalidObject;
                to.* = .{ .at = undefined, .kind = elfKind(machine, number) orelse return r.refuse(error.GapObjectRelocation, "kind {d} of {t} in {s}", .{ number, machine, home.name }), .target = .{ .symbol = symbol }, .addend = try r.int(i64, at + 16) };
                const width: u64 = switch (to.kind) {
                    .pointer => 8,
                    .distance => |w| w,
                    else => 4,
                };
                if (place > home.bytes.len or width > home.bytes.len - place) return error.InvalidObject;
                to.at = std.math.cast(u32, place) orelse return error.InvalidObject;
            }
            home.relocations = list;
        },
        9 => if (h.info < sections.len and sections[h.info].kind != .ignored) return r.refuse(error.GapObjectRelocation, "ones without addends in {s}", .{sections[h.info].name}),
        else => {},
    };
    return .{ .format = .elf, .machine = machine, .sections = sections, .symbols = symbols };
}

fn elfKind(machine: Machine, number: u32) ?Relocation.Kind {
    return switch (machine) {
        .x86_64 => switch (number) {
            1 => .pointer,
            2, 4 => .{ .distance = 4 },
            24 => .{ .distance = 8 },
            9, 41, 42 => .slot_distance,
            else => null,
        },
        .aarch64 => switch (number) {
            257 => .pointer,
            260 => .{ .distance = 8 },
            261 => .{ .distance = 4 },
            275, 276 => .page,
            // The instruction says how many bits it leaves out.
            277, 278, 284, 285, 286, 299 => .low,
            282, 283 => .branch,
            311 => .slot_page,
            312 => .slot_low,
            else => null,
        },
    };
}

/// The files of an archive, in order. What it says about itself is no file of it.
pub const Archive = struct {
    b: S,
    at: usize = 8,
    /// Where GNU's archives keep the names that are too long for a header.
    names: S = "",

    pub fn init(b: S) ?Archive {
        return if (std.mem.startsWith(u8, b, "!<arch>\n")) .{ .b = b } else null;
    }

    pub fn next(x: *Archive) Error!?struct { name: S, bytes: S } {
        while (x.at < x.b.len) {
            if (x.b.len - x.at < 60) return error.InvalidObject;
            const head = x.b[x.at..][0..60];
            if (!std.mem.eql(u8, head[58..], "`\n")) return error.InvalidObject;
            const size = std.fmt.parseInt(u32, std.mem.trimEnd(u8, head[48..58], " "), 10) catch return error.InvalidObject;
            const start = x.at + 60;
            if (size > x.b.len - start) return error.InvalidObject;
            var bytes = x.b[start..][0..size];
            x.at = start + size + (size & 1);
            var name = std.mem.trimEnd(u8, head[0..16], " ");
            if (std.mem.eql(u8, name, "//")) {
                x.names = bytes;
                continue;
            }
            if (std.mem.eql(u8, name, "/") or std.mem.eql(u8, name, "/SYM64/")) continue;
            if (std.mem.cutPrefix(u8, name, "#1/")) |digits| {
                const len = std.fmt.parseInt(u32, digits, 10) catch return error.InvalidObject;
                if (len > bytes.len) return error.InvalidObject;
                name = std.mem.trimEnd(u8, bytes[0..len], "\x00");
                bytes = bytes[len..];
            } else if (name.len > 1 and name[0] == '/') {
                const from = std.fmt.parseInt(u32, name[1..], 10) catch return error.InvalidObject;
                if (from >= x.names.len) return error.InvalidObject;
                name = x.names[from..];
                name = name[0 .. std.mem.findAny(u8, name, "/\n") orelse name.len];
            } else name = std.mem.trimEnd(u8, name, "/");
            if (std.mem.startsWith(u8, name, "__.SYMDEF")) continue;
            return .{ .name = name, .bytes = bytes };
        }
        return null;
    }
};
