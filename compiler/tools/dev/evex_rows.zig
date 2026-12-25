//! The encoding of every instruction with EVEX or VEX, read out of what LLVM's assembler makes of each of its names
//! with each shape of operands.
const std = @import("std");
const builtin = @import("builtin");
const r = @import("run.zig");
const elf = @import("elf.zig");
const Dev = r.Dev;
const S = []const u8;
const A = std.mem.Allocator;
const ArrayList = std.ArrayList;
const Io = std.Io;
const math = std.math;
const mem = std.mem;
const testing = std.testing;

pub const usage =
    \\dev evex-rows                 writes codegen/x86_64/evex_rows.txt: the encoding of each instruction with EVEX or VEX
    \\  Needs clang. Then: `dev asm-cases`, which checks the assembler against the same rows. A line is
    \\  NAME ENCODING MAP PREFIX W LENGTH OPCODE DIGIT SCALE ROLES OPERANDS FLAGS
    \\  ENCODING: `e` EVEX, `v` VEX, `x` VEX that only `{vex}` before the name asks for. SCALE: what one byte of
    \\  displacement counts in. ROLES has one letter for each operand: `r` and `m` are the fields of ModRM, `v` the one
    \\  of the prefix, `i` is the last byte. OPERANDS: x y z vectors, k a mask, d q general registers, a number the bytes
    \\  in memory, `4y` elements of 4 bytes at the indices in a ymm. Forms that differ only in that a register stands for
    \\  memory are one line, as in `x/16`. FLAGS: k mask, z zeroing, bN broadcasts elements of N bytes, e a rounding, s0
    \\  and s2 quiet faults with that length, or `-`.
    \\
;

const features =
    "avx512f avx512cd avx512vl avx512dq avx512bw avx512vbmi avx512vbmi2 avx512vnni avx512ifma avx512bitalg avx512bf16 avx512fp16 avx512vpopcntdq avx512vp2intersect gfni vaes vpclmulqdq avxvnni avxifma avxneconvert";

const Operand = union(enum) {
    x,
    y,
    z,
    k,
    d,
    q,
    /// The bytes.
    memory: u8,
    /// Elements of so many bytes at the indices in a vector.
    indexed: struct { element: u8, index: enum { x, y, z } },
    immediate,

    /// Null for what has no register.
    fn number(o: Operand, i: usize, old: bool) ?u8 {
        const at: u8 = @intCast(i);
        return switch (o) {
            .x, .y, .z => (if (old) @as(u8, 8) else 17) + at,
            .k => 2 + at,
            .d, .q => 12 + at,
            .memory, .indexed, .immediate => null,
        };
    }

    fn isMemory(o: Operand) bool {
        return switch (o) {
            .memory, .indexed => true,
            .x, .y, .z, .k, .d, .q, .immediate => false,
        };
    }

    fn width(o: Operand) u8 {
        return switch (o) {
            .x => 16,
            .y => 32,
            .z => 64,
            .d => 4,
            .q => 8,
            .k, .memory, .indexed, .immediate => 0,
        };
    }

    fn write(o: Operand, w: *Io.Writer) !void {
        switch (o) {
            .x, .y, .z, .k, .d, .q => try w.writeAll(@tagName(o)),
            .memory => |n| try w.print("{d}", .{n}),
            .indexed => |v| try w.print("{d}{t}", .{ v.element, v.index }),
            .immediate => try w.writeByte('i'),
        }
    }

    fn assembly(o: Operand, w: *Io.Writer, i: usize, old: bool) !void {
        switch (o) {
            .x, .y, .z => try w.print("{t}mm{d}", .{ o, o.number(i, old).? }),
            .k => try w.print("k{d}", .{o.number(i, old).?}),
            .d => try w.print("r{d}d", .{o.number(i, old).?}),
            .q => try w.print("r{d}", .{o.number(i, old).?}),
            .immediate => try w.writeByte('7'),
            .indexed => |v| try w.print("{s} ptr [rax + {t}mm20*1 + 64]", .{ size(v.element), v.index }),
            .memory => |n| try w.print("{s} ptr [rax + 64]", .{size(n)}),
        }
    }
};

const sizes = [_]u8{ 1, 2, 4, 8, 16, 32, 64 };

fn size(n: u8) S {
    return ([_]S{ "byte", "word", "dword", "qword", "xmmword", "ymmword", "zmmword" })[@ctz(n)];
}

const Shape = []const Operand;

/// What stands beside the operands.
const Extra = struct { mask: S = "", last: S = "", cast: u8 = 0, vex: bool = false, old: bool = false };

fn write(w: *Io.Writer, name: S, shape: Shape, extra: Extra) !void {
    try w.print("{s}{s} ", .{ if (extra.vex) "{vex} " else "", name });
    // Before a number and before a general register.
    const at = shape.len - @intFromBool(shape.len > 2 and switch (shape[shape.len - 1]) {
        .immediate, .d, .q => true,
        .x, .y, .z, .k, .memory, .indexed => false,
    });
    for (shape, 0..) |o, i| {
        if (i != 0) try w.writeAll(", ");
        if (i == at and extra.last.len != 0) try w.print("{s}, ", .{extra.last});
        try o.assembly(w, i, extra.old);
        if (extra.cast != 0 and o.isMemory()) try w.print("{{1to{d}}}", .{extra.cast});
        if (i == 0) try w.writeAll(extra.mask);
    }
    if (at == shape.len and extra.last.len != 0) try w.print(", {s}", .{extra.last});
}

const Fields = struct {
    encoding: enum { e, v, x },
    map: u8,
    prefix: u8,
    w: u8,
    length: u8,
    opcode: u8,
    /// Of an instruction without an operand in that field.
    digit: ?u8,
    roles: [4]u8,
};
const Decoded = struct { fields: Fields, scale: ?u8 };

/// The fields of the encoding, and which operand is in which. Null for one of the older encodings.
fn decode(shape: Shape, b: S, old: bool) !?Decoded {
    if (b.len < 4 or b[0] != 0x62 and b[0] != 0xc4 and b[0] != 0xc5) return null;
    var f: Fields = undefined;
    const evex = b[0] == 0x62;
    const front: usize = switch (b[0]) {
        0x62 => 6,
        0xc4 => 5,
        else => 4,
    };
    if (b.len < front) return null;
    const modrm = b[front - 1];
    f.opcode = b[front - 2];
    const field = modrm >> 3 & 7;
    const register = modrm >> 6 == 3;
    var reg: u8 = undefined;
    var rm: u8 = undefined;
    var v: u8 = undefined;
    if (evex) {
        f.encoding = .e;
        f.map = b[1] & 7;
        f.prefix = b[2] & 3;
        f.w = b[2] >> 7;
        f.length = b[3] >> 5 & 3;
        reg = (~b[1] >> 7 & 1) << 3 | (~b[1] >> 4 & 1) << 4 | field;
        rm = (~b[1] >> 5 & 1) << 3 | (~b[1] >> 6 & 1) << 4 | (modrm & 7);
        v = (~b[3] >> 3 & 1) << 4 | (~b[2] >> 3 & 15);
    } else {
        const short = b[0] == 0xc5;
        const p = if (short) b[1] else b[2];
        f.encoding = .v;
        f.map = if (short) 1 else b[1] & 31;
        f.prefix = p & 3;
        f.w = if (short) 0 else p >> 7;
        f.length = p >> 2 & 1;
        reg = (~b[1] >> 7 & 1) << 3 | field;
        rm = (if (short) 0 else (~b[1] >> 5 & 1) << 3) | (modrm & 7);
        v = ~p >> 3 & 15;
    }
    f.roles = @splat(0);
    for (shape, f.roles[0..shape.len], 0..) |o, *role, i| {
        const n = o.number(i, old) orelse {
            if (o != .immediate and register) return error.RegisterForMemory;
            role.* = if (o == .immediate) 'i' else 'm';
            continue;
        };
        var places: u8 = 0;
        for ([_]struct { u8, bool }{ .{ 'r', reg == n }, .{ 'm', register and rm == n }, .{ 'v', v == n } }) |place| {
            if (place[1]) {
                role.* = place[0];
                places += 1;
            }
        }
        if (places != 1) return null;
    }
    // LLVM takes a number for a rounding here, which no other assembler does.
    if (f.length == 3) return null;
    f.digit = if (mem.findScalar(u8, &f.roles, 'r') == null) reg & 7 else null;
    const sib = @intFromBool(modrm & 7 == 4);
    // A name can hold the last byte, and then it is another name for something that has a row.
    if (b.len != front + @intFromBool(shape[shape.len - 1] == .immediate) + (if (register)
        0
    else
        @as(usize, 1) + sib))
    {
        return null;
    }
    if (register) return .{ .fields = f, .scale = null };
    if (modrm >> 6 != 1) return error.LongDisplacement;
    const displacement = b[front + sib];
    if (displacement == 0) return error.NoDisplacement;
    return .{ .fields = f, .scale = 64 / displacement };
}

const Form = struct { name: S, shape: Shape, is: Decoded };

/// A text to assemble, and what became of it.
const Texts = struct {
    d: *Dev,
    all: ArrayList(S) = .empty,

    fn add(t: *Texts, name: S, shape: Shape, extra: Extra) !void {
        var out: Io.Writer.Allocating = .init(t.d.a);
        try write(&out.writer, name, shape, extra);
        try t.all.append(t.d.a, out.written());
    }

    /// The bytes of each text, or null for one that is no instruction.
    fn code(t: *Texts) ![]const ?S {
        const d = t.d;
        const dir = try d.scratch();
        defer d.discard(dir);
        const from = try d.path(&.{ dir, "a.s" });
        const to = try d.path(&.{ dir, "a.o" });
        var argv: ArrayList(S) = .empty;
        try argv.appendSlice(
            d.a,
            &.{
                "clang", "--target=x86_64-unknown-linux-gnu",
                "-c",    "-ferror-limit=0",
                "-w",    "-Qunused-arguments",
                from,    "-o",
                to,
            },
        );
        var it = mem.splitScalar(u8, features, ' ');
        while (it.next()) |feature| try argv.append(d.a, try d.fmt("-m{s}", .{feature}));

        const bytes = try d.a.alloc(?S, t.all.items.len);
        const good = try d.a.alloc(bool, bytes.len);
        @memset(good, true);
        try t.source(from, good, false);
        switch (try d.ask(.{ .argv = argv.items })) {
            .ok => {},
            .refused => |said| {
                var said_lines = r.lines(said);
                while (said_lines.next()) |line| {
                    const at = mem.find(u8, line, "a.s:") orelse continue;
                    const number, const rest = mem.cutScalar(u8, line[at + "a.s:".len ..], ':') orelse continue;
                    _, const kind = mem.cut(u8, rest, ": ") orelse continue;
                    // The first line is the directive.
                    if (r.starts(kind, "error")) good[try std.fmt.parseInt(usize, number, 10) - 2] = false;
                }
            },
        }
        try t.source(from, good, true);
        switch (try d.ask(.{ .argv = argv.items })) {
            .ok => {},
            .refused => |said| {
                try d.note("{s}", .{said});
                return error.NotAssembled;
            },
        }
        const marked = try elf.marked(d.a, try d.read(to), mem.countScalar(bool, good, true));
        var n: usize = 0;
        for (bytes, good) |*b, yes| {
            b.* = if (yes) marked[n] else null;
            n += @intFromBool(yes);
        }
        t.all.clearRetainingCapacity();
        return bytes;
    }

    fn source(t: *Texts, path: S, good: []const bool, marks: bool) !void {
        var out: Io.Writer.Allocating = .init(t.d.a);
        try out.writer.writeAll(".intel_syntax noprefix\n");
        for (t.all.items, good) |text, yes| {
            if (yes) try out.writer.print("{s}\n{s}", .{ text, if (marks) elf.mark_text else "" });
        }
        try t.d.write(path, out.written());
    }
};

/// From the table of the assembler in clang, which has each name after its length.
fn names(d: *Dev) ![]const S {
    const found = if (builtin.os.tag == .macos) try d.text(.{ .argv = &.{ "xcrun", "-f", "clang" } }) else program: {
        var it = mem.splitScalar(u8, d.env.get("PATH") orelse "", std.fs.path.delimiter);
        while (it.next()) |dir| {
            const path = try d.path(&.{ dir, if (builtin.os.tag == .windows) "clang.exe" else "clang" });
            if (try d.exists(path)) break :program path;
        }
        try d.note("evex-rows: no clang on PATH\n", .{});
        return error.Refused;
    };
    const data = try d.read(try d.real(found));
    var all: ArrayList(S) = .empty;
    var i: usize = 0;
    while (i + 5 < data.len) : (i += 1) {
        const n = data[i];
        if (n < 4 or n > 0x14 or data[i + 1] != 'v' and data[i + 1] != 'k') continue;
        const end = i + 1 + n;
        if (end + 1 >= data.len) break;
        const name = data[i + 1 .. end];
        // A neighbour that is in the table too tells it from other text.
        const next = data[end];
        if (next == 0 or next >= 0x20 or end + 1 + next > data.len) continue;
        if (!small(name, false) or !small(data[end + 1 ..][0..next], true)) continue;
        // It writes two masks, and its text names one of them.
        if (!r.starts(name, "vp2intersect")) try all.append(d.a, name);
    }
    return r.sorted(all.items);
}

fn small(text: S, dot: bool) bool {
    for (text) |c| if (!(std.ascii.isLower(c) or std.ascii.isDigit(c) or dot and c == '.')) return false;
    return true;
}

fn shapes(a: A) ![]const Shape {
    const kinds = [_]Operand{ .x, .y, .z, .k, .d, .q };
    var all: ArrayList(Shape) = .empty;
    for (1..4) |n| {
        var at: [3]usize = @splat(0);
        while (true) {
            const shape = try a.alloc(Operand, n + 1);
            for (shape[0..n], at[0..n]) |*o, k| o.* = kinds[k];
            shape[n] = .immediate;
            try all.append(a, shape[0..n]);
            if (n > 1) try all.append(a, shape);
            var i = n;
            while (i > 0) {
                i -= 1;
                at[i] += 1;
                if (at[i] < kinds.len) break;
                at[i] = 0;
            } else break;
        }
    }
    // Only from memory, only to it, and with a mask as the result.
    for (kinds, 0..) |o, k| {
        for (sizes) |n| {
            const m: Operand = .{ .memory = n };
            for ([_]Shape{ &.{ o, m }, &.{ m, o }, &.{ o, m, .immediate }, &.{ m, o, .immediate } }) |shape| {
                try all.append(a, try a.dupe(Operand, shape));
            }
            if (k < 3) {
                for ([_]Shape{
                    &.{ o, o, m },              &.{ o, o, m, .immediate }, &.{ .k, o, m },
                    &.{ .k, o, m, .immediate },
                }) |shape| {
                    try all.append(a, try a.dupe(Operand, shape));
                }
            }
        }
    }
    return all.items;
}

/// At a vector of addresses.
fn indexed(a: A) ![]const Shape {
    var all: ArrayList(Shape) = .empty;
    for ([_]Operand{ .x, .y, .z }) |o| {
        for ([_]u8{ 4, 8 }) |element| {
            inline for (.{ .x, .y, .z }) |index| {
                const m: Operand = .{ .indexed = .{ .element = element, .index = index } };
                for ([_]Shape{ &.{ o, m }, &.{ m, o } }) |shape| try all.append(a, try a.dupe(Operand, shape));
            }
        }
    }
    return all.items;
}

/// The letters of a row, in this order.
const Flags = struct {
    k: bool = false,
    z: bool = false,
    b: ?u8 = null,
    e: bool = false,
    s: ?u8 = null,

    fn add(f: *Flags, o: Flags) !void {
        f.k = f.k or o.k;
        f.z = f.z or o.z;
        f.e = f.e or o.e;
        if (o.b) |n| {
            if (f.b != null and f.b.? != n) return error.TwoBroadcasts else {
                f.b = n;
            }
        }
        if (o.s) |n| {
            if (f.s != null and f.s.? != n) return error.TwoLengths else {
                f.s = n;
            }
        }
    }
};

pub fn run(d: *Dev, args: []const S) !r.Exit {
    if (args.len != 0) return error.Usage;
    const all = try names(d);
    const plain = try shapes(d.a);
    const at_vectors = try indexed(d.a);
    try d.note("{d} names, {d} shapes\n", .{ all.len, plain.len + at_vectors.len });

    var forms: ArrayList(Form) = .empty;
    // With registers that only EVEX has, and then without, which finds the forms with VEX.
    for ([_]bool{ false, true }) |old| {
        var probes: ArrayList(struct { S, Shape }) = .empty;
        var texts: Texts = .{ .d = d };
        for (all, 0..) |name, n| {
            for (plain) |shape| {
                if (old and wide(shape)) continue;
                try probes.append(d.a, .{ name, shape });
                try texts.add(name, shape, .{ .old = old });
            }
            if (!old and (r.has(name, "gather") or r.has(name, "scatter"))) {
                for (at_vectors) |shape| {
                    try probes.append(d.a, .{ name, shape });
                    try texts.add(name, shape, .{ .mask = " {k1}" });
                }
            }
            if (probes.items.len < 200_000 and n + 1 != all.len) continue;
            for (probes.items, try texts.code()) |probe, code| {
                const is = try decode(probe[1], code orelse continue, old) orelse continue;
                if (is.fields.encoding == .v or !old) {
                    try forms.append(d.a, .{ .name = probe[0], .shape = probe[1], .is = is });
                }
            }
            probes.clearRetainingCapacity();
        }
    }
    // Found again without the high registers, or a name that has the same shape twice.
    mem.sort(Form, forms.items, {}, before);
    forms.items.len = unique(forms.items);
    try onlyAsked(d, &forms);
    return rows(d, forms.items);
}

fn wide(shape: Shape) bool {
    for (shape) |o| if (o == .z) return true;
    return false;
}

fn compareShapes(x: Shape, y: Shape) math.Order {
    var one: [64]u8 = undefined;
    var other: [64]u8 = undefined;
    for (x[0..@min(x.len, y.len)], y[0..@min(x.len, y.len)]) |p, q| {
        var a: Io.Writer = .fixed(&one);
        var b: Io.Writer = .fixed(&other);
        p.write(&a) catch unreachable;
        q.write(&b) catch unreachable;
        const order = mem.order(u8, a.buffered(), b.buffered());
        if (order != .eq) return order;
    }
    return math.order(x.len, y.len);
}

fn compare(x: Form, y: Form) math.Order {
    const by_name = mem.order(u8, x.name, y.name);
    if (by_name != .eq) return by_name;
    const by_shape = compareShapes(x.shape, y.shape);
    if (by_shape != .eq) return by_shape;
    return math.order(@backingInt(x.is.fields.encoding), @backingInt(y.is.fields.encoding));
}

fn before(_: void, x: Form, y: Form) bool {
    return compare(x, y) == .lt;
}

/// The last of equal ones stays.
fn unique(forms: []Form) usize {
    var n: usize = 0;
    for (forms) |form| {
        if (n == 0 or compare(forms[n - 1], form) != .eq) n += 1;
        forms[n - 1] = form;
    }
    return n;
}

/// Adds the forms with VEX of what the name alone gives EVEX.
fn onlyAsked(d: *Dev, forms: *ArrayList(Form)) !void {
    var texts: Texts = .{ .d = d };
    var some: ArrayList(Form) = .empty;
    for (forms.items, 0..) |form, i| {
        const next = if (i + 1 < forms.items.len) forms.items[i + 1] else form;
        const both = i + 1 < forms.items.len and
            r.eql(next.name, form.name) and
            compareShapes(next.shape, form.shape) == .eq;
        if (form.is.fields.encoding != .e or both or wide(form.shape)) continue;
        try some.append(d.a, form);
        try texts.add(form.name, form.shape, .{ .vex = true, .old = true });
    }
    for (some.items, try texts.code()) |form, code| {
        var is = try decode(form.shape, code orelse continue, true) orelse continue;
        if (is.fields.encoding != .v) continue;
        is.fields.encoding = .x;
        try forms.append(d.a, .{ .name = form.name, .shape = form.shape, .is = is });
    }
    mem.sort(Form, forms.items, {}, before);
}

/// What else each form with EVEX takes.
fn decorations(d: *Dev, forms: []const Form) ![]const Flags {
    const flags = try d.a.alloc(Flags, forms.len);
    @memset(flags, .{});
    const What = union(enum) { k, z, e, s, b: u8 };
    var texts: Texts = .{ .d = d };
    var asked: ArrayList(struct { usize, What }) = .empty;
    for (forms, 0..) |form, i| {
        if (form.is.fields.encoding != .e) continue;
        var memory: ?usize = null;
        // A gather always has a mask.
        const gathers = for (form.shape, 0..) |o, at| {
            if (o == .memory) memory = at;
            if (o == .indexed) break true;
        } else false;
        if (gathers) continue;
        try asked.append(d.a, .{ i, .k });
        try texts.add(form.name, form.shape, .{ .mask = " {k1}" });
        try asked.append(d.a, .{ i, .z });
        try texts.add(form.name, form.shape, .{ .mask = " {k1} {z}" });
        const at = memory orelse {
            try asked.append(d.a, .{ i, .e });
            try texts.add(form.name, form.shape, .{ .last = "{rn-sae}" });
            try asked.append(d.a, .{ i, .s });
            try texts.add(form.name, form.shape, .{ .last = "{sae}" });
            continue;
        };
        // A broadcast names the size of an element, which is no size of the operand.
        const bytes = form.shape[at].memory;
        if (bytes >= 8) {
            for ([_]u8{ 2, 4, 8 }) |element| {
                if (bytes > element) {
                    const shape = try d.a.dupe(Operand, form.shape);
                    shape[at] = .{ .memory = element };
                    try asked.append(d.a, .{ i, .{ .b = element } });
                    try texts.add(form.name, shape, .{ .cast = bytes / element });
                }
            }
        }
    }
    for (asked.items, try texts.code()) |ask, code| {
        const b = code orelse continue;
        if (b[0] != 0x62) continue;
        const length = b[3] >> 5 & 3;
        if (ask[1] == .e and length != 0) return error.RoundingWithLength;
        try flags[ask[0]].add(switch (ask[1]) {
            .k => .{ .k = true },
            .z => .{ .z = true },
            .e => .{ .e = true },
            .s => .{ .s = length },
            .b => |n| .{ .b = n },
        });
    }
    return flags;
}

/// Forms that differ only in what stands in the field of ModRM for registers and memory.
const Row = struct {
    form: Form,
    at: ?usize,
    places: ArrayList(Operand),
    scale: ?u8,
    flags: Flags,

    fn takes(row: Row, form: Form, at: ?usize) bool {
        if (!r.eql(row.form.name, form.name) or
            !std.meta.eql(row.form.is.fields, form.is.fields) or
            row.form.shape.len != form.shape.len)
        {
            return false;
        }
        if (at == null) return compareShapes(row.form.shape, form.shape) == .eq;
        return compareShapes(row.form.shape[0..at.?], form.shape[0..at.?]) == .eq and
            compareShapes(row.form.shape[at.? + 1 ..], form.shape[at.? + 1 ..]) == .eq;
    }
};

fn rows(d: *Dev, forms: []const Form) !r.Exit {
    const flags = try decorations(d, forms);
    var all: ArrayList(Row) = .empty;
    var first: usize = 0;
    for (forms, flags) |form, flag| {
        const at = mem.findScalar(u8, &form.is.fields.roles, 'm');
        if (all.items.len != 0 and !r.eql(all.items[all.items.len - 1].form.name, form.name)) first = all.items.len;
        const row = for (all.items[first..]) |*row| {
            if (row.takes(form, at)) break row;
        } else row: {
            try all.append(d.a, .{ .form = form, .at = at, .places = .empty, .scale = null, .flags = .{} });
            break :row &all.items[all.items.len - 1];
        };
        if (at) |i| try row.places.append(d.a, form.shape[i]);
        try row.flags.add(flag);
        if (form.is.scale) |n| {
            if (row.scale != null and row.scale.? != n) {
                try d.note("evex-rows: two scales for {s}\n", .{form.name});
                return error.TwoScales;
            }
            row.scale = n;
        }
    }
    var out: ArrayList(S) = .empty;
    var count: usize = 0;
    for (all.items, 0..) |*row, i| {
        try out.append(d.a, try spelled(d.a, row));
        if (i == 0 or !r.eql(all.items[i - 1].form.name, row.form.name)) count += 1;
    }
    try d.write(
        try d.path(&.{ d.compiler, "src", "codegen", "x86_64", "evex_rows.txt" }),
        try mem.concat(d.a, u8, r.sorted(out.items)),
    );
    try d.note("{d} rows of {d} names\n", .{ all.items.len, count });
    return .ok;
}

fn spelled(a: A, row: *Row) !S {
    var out: Io.Writer.Allocating = .init(a);
    const w = &out.writer;
    const f = row.form.is.fields;
    try w.print("{s} {t} {d} {d} {d} {d} {x:0>2} ", .{
        row.form.name,
        f.encoding,
        f.map,
        f.prefix,
        f.w,
        f.length,
        f.opcode,
    });
    if (f.digit) |n| try w.print("{d}", .{n}) else try w.writeByte('-');
    try w.print(" {d} {s} ", .{ row.scale orelse 0, f.roles[0..row.form.shape.len] });
    for (row.form.shape, 0..) |o, i| {
        if (i != 0) try w.writeByte(',');
        if (row.at == null or i != row.at.?) {
            try o.write(w);
            continue;
        }
        mem.sort(Operand, row.places.items, {}, struct {
            /// Registers, by width, and then memory, by its text.
            fn less(_: void, x: Operand, y: Operand) bool {
                if (x.isMemory() != y.isMemory()) return y.isMemory();
                if (x.width() != y.width()) return x.width() < y.width();
                return compareShapes(&.{x}, &.{y}) == .lt;
            }
        }.less);
        for (row.places.items, 0..) |place, n| {
            if (n != 0) try w.writeByte('/');
            try place.write(w);
        }
    }
    try w.writeByte(' ');
    const flags = row.flags;
    if (std.meta.eql(flags, .{})) try w.writeByte('-');
    if (flags.k) try w.writeByte('k');
    if (flags.z) try w.writeByte('z');
    if (flags.b) |n| try w.print("b{d}", .{n});
    if (flags.e) try w.writeByte('e');
    if (flags.s) |n| try w.print("s{d}", .{n});
    try w.writeByte('\n');
    return out.written();
}

test "the fields of an encoding" {
    // vaddps zmm17, zmm18, zmmword ptr [rax + 64]
    const shape = [_]Operand{ .z, .z, .{ .memory = 64 } };
    const got = (try decode(&shape, "\x62\xe1\x6c\x40\x58\x48\x01", false)).?;
    try testing.expectEqualStrings("rvm", got.fields.roles[0..3]);
    try testing.expectEqual(64, got.scale.?);
    try testing.expectEqual(2, got.fields.length);
    // kmovb k2, r13d
    try testing.expectEqualStrings(
        "rm",
        (try decode(&.{ .k, .d }, "\xc4\xc1\x79\x92\xd5", false)).?.fields.roles[0..2],
    );
    // Another register than the text names.
    try testing.expectEqual(null, try decode(&shape, "\x62\xe1\x64\x40\x58\x48\x01", false));
}
