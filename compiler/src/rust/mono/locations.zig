//! `core::panic::Location` values for calls that report their caller.
//! A record holds the address of its file name, so it is an initialized global.
const std = @import("std");
const IdMap = @import("../map.zig").Map;
const code = @import("../code/lower.zig");
const g = @import("../flow/graph.zig");
const constants = code.constants;
const S = []const u8;

const ImageId = constants.ImageId;
const Crate = @import("../names/crate.zig").Crate;
const input = @import("../names/builtin/input.zig");
const mem = std.mem;
const Key = struct { file: ImageId, line: u32, column: u32 };

pub const Locations = struct {
    files: std.StringHashMapUnmanaged(ImageId) = .empty,
    made: IdMap(Key, ImageId) = .empty,
    offsets: ?[3]u32 = null,

    /// Tells lowering what each block of a prepared body reports.
    pub fn body(self: *Locations, queue: anytype, b: *const g.Body, opts: code.calls.Options) !void {
        for (b.blocks, 0..) |block, i| {
            if (!try code.calls.needsLocation(queue.ts, b, opts, @fromBackingInt(@intCast(i)))) continue;
            try self.at(queue, .{ .crate = b.crateOf(block), .origin = block.origin }, block.terminator == .call);
        }
    }

    /// `called` when an operator there is a function of its type.
    pub fn at(self: *Locations, queue: anytype, site: constants.Site, called: bool) !void {
        if (queue.asks) |asks| try asks.add(.{ .site = .{ .site = site, .called = called } });
        if (queue.pool.locations.contains(site)) return;
        // The site is a separate request above. Replay locates it again in the current source.
        const home = queue.q.db.crates.unkept[site.crate];
        const found = try position(queue, site, called);
        const where = found.text.place(found.byte);
        try queue.pool.locate(
            site,
            try self.record(queue, home.options.printed, found.text.file, where.line, where.column),
        );
    }

    fn position(queue: anytype, site: constants.Site, called: bool) !input.Position {
        const home = queue.q.db.crates.unkept[site.crate];
        return input.position(home, site.origin.place.buffer, try reported(home, site.origin, called));
    }

    /// For a sentence. What asks for it depends on lines, which no record compares.
    pub fn shown(queue: anytype, site: constants.Site) !S {
        const found = try position(queue, site, true);
        const where = found.text.place(found.byte);
        const printed = queue.q.db.crates.unkept[site.crate].options.printed;
        const file = if (printed) |p| try p.file(queue.scratch, found.text.file) else found.text.file;
        return std.fmt.allocPrint(queue.scratch, "{s}:{d}:{d}", .{ file, where.line, where.column });
    }

    /// The token that stands for an expression.
    fn reported(
        home: *const Crate,
        origin: @FieldType(constants.Site, "origin"),
        called: bool,
    ) error{MissingBracket}!u32 {
        const place = origin.place;
        const tree = home.ast(place.buffer);
        const v = home.view(place.buffer);
        const first = @backingInt(origin.token);
        // What it starts with, and a token of the expression itself.
        const start: u32, const own: u32 = switch (tree.get(place.node)) {
            // The receiver of a method may start lines above.
            .expr_method => |x| .{ @backingInt(x.name), @backingInt(x.name) + 1 },
            .expr_index => |x| blk: {
                const open = try before(v, @backingInt(tree.token(x.index)), .l_bracket);
                break :blk .{ if (called) open else first, open };
            },
            .expr_call => |x| .{
                first,
                if (x.args.len != 0)
                    try before(v, @backingInt(tree.token(tree.list(x.args)[0])), .l_paren)
                else
                    try after(v, first, .l_paren),
            },
            inline .expr_binary, .expr_assign_op => |x| .{ first, @backingInt(x.op_token) },
            // A block is found by its brace, and one that makes a coroutine starts at the words before it.
            .block => |x| blk: {
                const words: u32 = switch (x.kind) {
                    .async_, .gen => 1,
                    .async_move, .async_gen, .gen_move => 2,
                    .async_gen_move => 3,
                    .const_, .unsafe_, .plain, .try_ => 0,
                };
                break :blk .{ first - words, first - words };
            },
            else => .{ first, first },
        };
        // An expression that a macro makes of its arguments is the macro's.
        return if (v.origin(own).provenance == .source) start else own;
    }

    fn before(v: anytype, from: u32, tag: @TypeOf(v.tokens.tags[0])) error{MissingBracket}!u32 {
        var i = from;
        while (i != 0) {
            i -= 1;
            if (v.tokens.tags[i] == tag) return i;
        }
        return error.MissingBracket;
    }

    fn after(v: anytype, from: u32, tag: @TypeOf(v.tokens.tags[0])) error{MissingBracket}!u32 {
        for (v.tokens.tags[from..], from..) |t, i| if (t == tag) return @intCast(i);
        return error.MissingBracket;
    }

    fn record(
        self: *Locations,
        queue: anytype,
        printed: ?@import("../names/crate.zig").Printed,
        file: S,
        line: u32,
        column: u32,
    ) !ImageId {
        const name = self.files.get(file) orelse blk: {
            // The library may read the byte after the name, so it is there. The length leaves it out.
            const held = try queue.pool.plain(
                try mem.concat(
                    queue.scratch,
                    u8,
                    &.{ if (printed) |p| try p.file(queue.scratch, file) else file, "\x00" },
                ),
                1,
            );
            try self.files.put(queue.a, file, held);
            break :blk held;
        };
        const key: Key = .{ .file = name, .line = line, .column = column };
        if (self.made.get(key)) |d| return d;
        const offsets = self.offsets orelse try layout(queue);
        self.offsets = offsets;
        const word = queue.ts.word();
        var room: [size(8)]u8 = @splat(0);
        const bytes = room[0..size(word)];
        mem.writeInt(u32, bytes[offsets[0] + word ..][0..4], @intCast(queue.pool.image(name).bytes.len - 1), .little);
        mem.writeInt(u32, bytes[offsets[1]..][0..4], line, .little);
        mem.writeInt(u32, bytes[offsets[2]..][0..4], column, .little);
        const d = try queue.pool.holding(bytes, word, &.{.{ .offset = offsets[0], .target = name }});
        try queue.pool.place(d, false);
        try self.made.put(queue.a, key, d);
        return d;
    }

    /// Of its record, where an address has `word` bytes.
    fn size(word: u8) u32 {
        return 2 * @as(u32, word) + 8;
    }

    /// Where the library's record keeps its file name, line and column.
    fn layout(queue: anytype) ![3]u32 {
        const ts = queue.ts;
        const def = queue.q.lang(.panic_location) orelse return error.GapPanicRuntime;
        const t = try ts.make(.{ .adt = .{ .def = def, .args = try ts.list(&.{.of(.region, .re_erased)}) } });
        const info = try queue.layout.get(try queue.represent(t, .no_args));
        const names = [_]S{ "filename", "line", "col" };
        const word = ts.word();
        const widths = [_]u32{ 2 * @as(u32, word), 4, 4 };
        const fields = (try queue.q.adt(def)).variants[0].fields;
        if (info.size != size(word) or info.alignment != word or fields.len != info.offsets.len) {
            return error.GapLocationLayout;
        }
        var result: [3]u32 = undefined;
        for (names, widths, &result) |name, width, *offset| {
            offset.* = for (fields, info.offsets) |f, o| {
                if (mem.eql(u8, queue.q.text(queue.q.name(f)), name)) {
                    break std.math.cast(u32, o) orelse return error.GapLocationLayout;
                }
            } else return error.GapLocationLayout;
            if (offset.* % @min(width, word) != 0 or offset.* + width > size(word)) return error.GapLocationLayout;
        }
        return result;
    }
};
