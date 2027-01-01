//! What each item of a crate names: which other items its head and its body use, and which written word means which
//! item.
const std = @import("std");
const ids = @import("../ids.zig");
const defs = @import("../names/defs.zig");
const tree = @import("../syntax/tree.zig");
const tokens = @import("../syntax/tokens.zig");
const id = @import("id.zig");
const extent = @import("../names/extent.zig");
const imports = @import("../names/imports.zig");
const outline = @import("outline.zig");
const Outline = outline.Outline;
const none = outline.none;
const Map = @import("../map.zig").Map;
const Def = ids.Def;
const Place = defs.Place;
const Symbol = ids.Symbol;
const A = std.mem.Allocator;
const mem = std.mem;

pub const Use = extern struct { owner: u32, hidden: u32, target: Def };

/// What a written word means.
const Mark = struct {
    const unknown = std.math.maxInt(u32);
    /// No item: a local, a parameter.
    const nothing = unknown - 1;
    /// The calls of a macro gave it several meanings.
    const several = unknown - 2;
    /// Only the types of a body can say.
    const typed = unknown - 3;
    /// `cfg` turned it off.
    const off = unknown - 4;
    /// `cfg` turned off all that has it, but not what stands around it.
    const dead = unknown - 5;
};

pub const Uses = struct {
    a: A,
    o: *Outline,
    all: Map(Use, void) = .empty,
    targets: std.ArrayList(Def) = .empty,
    numbers: Map(Def, u32) = .empty,
    /// By file: of each token, a place in `targets` or a `Mark`.
    marks: []const []u32,
    shorthand: Map(ids.Span, void) = .empty,

    pub fn of(a: A, o: *Outline) !Uses {
        const marks = try a.alloc([]u32, o.files.len);
        for (marks, o.files) |*to, f| {
            to.* = try a.alloc(u32, o.c.view(f.buffer).tokens.tags.len);
            @memset(to.*, Mark.unknown);
        }
        var u: Uses = .{ .a = a, .o = o, .marks = marks };
        for (o.definitions) |x| {
            if (x.def != Def.none) {
                if (x.extent.name.unwrap()) |name| {
                    try u.word(x.place.buffer, @backingInt(name), x.def);
                }
            }
        }
        for (o.off.items) |x| @memset(marks[x.file][x.extent.first..x.extent.end], Mark.off);
        const gone = try u.turnedOff();
        for (gone, 0..) |list, i| try u.buffer(@fromBackingInt(@as(u32, @intCast(i))), list);
        for (gone, 0..) |list, i| for (list) |x| try u.goneFrom(@fromBackingInt(@as(u32, @intCast(i))), x);
        return u;
    }

    /// By buffer that a macro gave: what `cfg` turned off in it, the outermost only.
    fn turnedOff(u: *Uses) ![]const []const extent.Extent {
        const c = u.o.c;
        const all = try u.a.alloc([]const extent.Extent, u.o.homes.len);
        // What an attribute's macro replaced is in another buffer.
        var replaced: Map(Place, void) = .empty;
        for (c.sources()) |s| switch (s.from) {
            .file => {},
            .call => |by| try replaced.put(u.a, by, {}),
        };
        for (all, 0..) |*to, i| {
            const b: ids.Buffer = @fromBackingInt(@as(u32, @intCast(i)));
            to.* = &.{};
            if (u.o.isSource(b)) continue;
            const t = c.ast(b);
            var list: std.ArrayList(extent.Extent) = .empty;
            for (0..t.len()) |k| {
                const p: Place = .{ .buffer = b, .node = @fromBackingInt(@as(u32, @intCast(k))) };
                if (!c.inactive.contains(p) or replaced.contains(p)) continue;
                try list.append(u.a, try extent.any(u.a, t, c.view(b), p.node));
            }
            mem.sort(extent.Extent, list.items, {}, struct {
                fn before(_: void, x: extent.Extent, y: extent.Extent) bool {
                    return if (x.first != y.first) x.first < y.first else x.end > y.end;
                }
            }.before);
            var n: usize = 0;
            for (list.items) |x| {
                if (n == 0 or list.items[n - 1].end < x.end) {
                    list.items[n] = x;
                    n += 1;
                }
            }
            to.* = list.items[0..n];
        }
        return all;
    }

    /// Where a person wrote all of it in one piece, and nothing else came of that piece, the piece is turned off.
    fn goneFrom(u: *Uses, b: ids.Buffer, x: extent.Extent) !void {
        var file: u32 = none;
        var first: u32 = std.math.maxInt(u32);
        var end: u32 = 0;
        var count: u32 = 0;
        var alive = false;
        for (x.first..x.end) |i| {
            const at = u.source(b, @intCast(i)) orelse continue;
            const home = u.o.homes[@backingInt(at.buffer)].file;
            if (file == none) file = home;
            alive = alive or file != home;
            const slot = u.marks[home][at.token];
            if (slot == Mark.off) return;
            if (tokens.isIdentLike(u.o.c.view(at.buffer).tokens.tags[at.token])) {
                alive = alive or (slot != Mark.unknown and slot != Mark.dead);
            }
            first = @min(first, at.token);
            end = @max(end, at.token + 1);
            count += 1;
        }
        if (count == 0) return;
        if (!alive and end - first == count) {
            @memset(u.marks[file][first..end], Mark.off);
            const from_ = u.o.files[file].buffer;
            const v = u.o.c.view(from_);
            return u.o.unread.append(u.o.a, .{
                .id = try id.text(u.o.a, v, first, @min(end, first + 12)),
                .why = "cfg off",
                .file = file,
                .span = u.o.span(from_, .{ .first = first, .end = end, .body = end }),
            });
        }
        for (x.first..x.end) |i| {
            const at = u.source(b, @intCast(i)) orelse continue;
            const slot = &u.marks[u.o.homes[@backingInt(at.buffer)].file][at.token];
            if (slot.* == Mark.unknown and tokens.isIdentLike(u.o.c.view(at.buffer).tokens.tags[at.token])) {
                slot.* = Mark.dead;
            }
        }
    }

    fn buffer(u: *Uses, b: ids.Buffer, gone: []const extent.Extent) !void {
        const c = u.o.c;
        const t = c.ast(b);
        for (0..t.len()) |i| {
            const p: Place = .{ .buffer = b, .node = @fromBackingInt(@as(u32, @intCast(i))) };
            const token = @backingInt(t.token(p.node));
            if (for (gone) |x| {
                if (x.first <= token and token < x.end) break true;
            } else false) continue;
            switch (t.tag(p.node)) {
                .path => try u.path(p),
                .item_use => if (c.owners.get(p)) |d| {
                    const at: Place = .{ .buffer = b, .node = t.as(.item_use, p.node).tree };
                    var prefix: [128]Symbol = undefined;
                    try u.useTree(c.scope(d), at, &prefix, 0, .scope);
                },
                .pat_bind => {
                    const name = @backingInt(t.as(.pat_bind, p.node).name);
                    const r = c.path(p);
                    if (r != null and r.?.res == .def) try u.means(b, name, r.?) else try u.word(b, name, null);
                },
                .expr_method => u.later(b, @backingInt(t.as(.expr_method, p.node).name)),
                .field => if (t.as(.field, p.node).name.unwrap()) |name|
                    try u.word(b, @backingInt(name), c.owners.get(p)),
                inline .variant, .param_type, .param_const, .assoc_eq, .assoc_bound => |tag| {
                    const x = t.as(tag, p.node);
                    const name: ?tree.Token = if (@TypeOf(x.name) == tree.Token) x.name else x.name.unwrap();
                    // An associated type is found by the bounds.
                    if (name) |n| {
                        if (tag == .assoc_eq or tag == .assoc_bound) {
                            u.later(b, @backingInt(n));
                        } else {
                            try u.word(b, @backingInt(n), null);
                        }
                    }
                },
                .item_extern_crate => if (c.owners.get(p)) |d| {
                    const x = t.as(.item_extern_crate, p.node);
                    const name = c.column(d, .name);
                    if (c.table.@"extern"(name) catch unreachable) |root| {
                        try u.target(b, @backingInt(x.name), root);
                        try u.word(b, @backingInt(x.name), root);
                    }
                },
                else => {},
            }
        }
    }

    /// A path that names resolution followed. What is left of it depends on types.
    fn path(u: *Uses, p: Place) !void {
        const c = u.o.c;
        const t = c.ast(p.buffer);
        const r = c.path(p) orelse return;
        const segments = t.list(t.as(.path, p.node).segments);
        if (segments.len == 0) return;
        for (segments[segments.len - @min(r.unresolved, segments.len) ..]) |n| {
            u.later(p.buffer, @backingInt(t.token(n)));
        }
        if (r.unresolved >= segments.len) return;
        const known = segments.len - r.unresolved;
        try u.means(p.buffer, @backingInt(t.token(segments[known - 1])), r);
        if (known == 1 or u.identifier(p.buffer, @backingInt(t.token(segments[known - 2]))) == null) return;
        const scope = c.scopeAt(p) orelse return;
        const names = try u.a.alloc(Symbol, segments.len);
        defer u.a.free(names);
        for (segments, names) |n, *to| to.* = c.symbol(p, t.token(n));
        for (1..known) |n| {
            if (c.table.resolve(scope, .types, names[0..n], c.start(p))) |x| {
                if (x.unresolved == 0 and x.res == .def) {
                    try u.word(p.buffer, @backingInt(t.token(segments[n - 1])), x.res.def);
                }
            }
        }
    }

    fn useTree(u: *Uses, scope: Def, p: Place, prefix: *[128]Symbol, above: usize, begin: imports.Start) !void {
        const c = u.o.c;
        const t = c.ast(p.buffer);
        const x = t.as(.use_tree, p.node);
        var len = above;
        var start = begin;
        const r = if (x.kind == .nested) null else c.path(p);
        if (r) |found| if (found.res == .def) try u.target(p.buffer, @backingInt(t.token(p.node)), found.res.def);
        if (x.prefix != .none) {
            const at: Place = .{ .buffer = p.buffer, .node = x.prefix };
            const segments = t.list(t.as(.path, x.prefix).segments);
            if (above == 0 and start == .scope) start = c.useStart(at);
            if (above + segments.len > prefix.len) return error.ImportTooDeep;
            for (segments, 0..) |n, i| {
                const token = t.token(n);
                prefix[len] = c.symbol(at, token);
                len += 1;
                const last = i + 1 == segments.len and x.kind == .simple;
                const found = (if (last) r else c.table.resolve(scope, .types, prefix[0..len], start)) orelse continue;
                if (found.unresolved != 0) continue;
                // `use hex::hex;` brings a name that its own first word would find.
                const own = !last and len == 1 and start == .scope and r != null and std.meta.eql(r.?, found);
                if (own) {
                    if (c.table.@"extern"(prefix[0]) catch unreachable) |root| {
                        try u.word(p.buffer, @backingInt(token), root);
                    }
                } else if (found.res == .def) {
                    try u.word(p.buffer, @backingInt(token), found.res.def);
                } else {
                    try u.word(p.buffer, @backingInt(token), null);
                }
            }
        }
        for (t.list(x.children)) |n| try u.useTree(scope, .{ .buffer = p.buffer, .node = n }, prefix, len, start);
    }

    /// The word at a token means `r`, as far as it is resolved.
    fn means(u: *Uses, b: ids.Buffer, token: u32, r: defs.Partial) !void {
        switch (r.res) {
            .def => |d| {
                try u.target(b, token, d);
                try u.word(b, token, d);
            },
            .self_type, .self_constructor => |d| try u.target(b, token, d),
            .arbitrary_int,
            .prim,
            .local,
            .label,
            .tool,
            .static_lifetime,
            .inferred_lifetime,
            .bound_lifetime,
            => try u.word(
                b,
                token,
                null,
            ),
            .qualified, .err => {},
        }
    }

    /// The item around a token uses the one that `d` is a part of.
    pub fn target(u: *Uses, b: ids.Buffer, token: u32, d: Def) !void {
        try u.add(u.o.owner(b, token), u.o.hidden(b, token), d);
    }

    pub fn add(u: *Uses, owner: u32, hidden: bool, d: Def) !void {
        const item = id.itemOf(u.o.c, d);
        if (item == u.o.definitions[owner].def) return;
        try u.all.put(u.a, .{ .owner = owner, .hidden = @intFromBool(hidden), .target = item }, {});
    }

    /// Null: it names no item.
    pub fn word(u: *Uses, b: ids.Buffer, token: u32, d: ?Def) !void {
        try u.mark(u.identifier(b, token) orelse return, d, false);
    }

    /// `word` for one that a person wrote.
    pub fn mark(u: *Uses, at: ids.Span, d: ?Def, shorthand: bool) !void {
        const says = if (d) |x| if (named(u.o.c, x)) |item| try u.number(item) else Mark.nothing else Mark.nothing;
        const slot = &u.marks[u.o.homes[@backingInt(at.buffer)].file][at.token];
        if (slot.* == Mark.off) return;
        if (shorthand) {
            // The binding or local use at this same token named no item.
            if (slot.* == Mark.nothing) slot.* = Mark.unknown;
            try u.shorthand.put(u.a, at, {});
        }
        slot.* = if (slot.* == Mark.unknown or slot.* == Mark.typed or slot.* == Mark.dead or slot.* == says)
            says
        else
            Mark.several;
    }

    fn later(u: *Uses, b: ids.Buffer, token: u32) void {
        const at = u.identifier(b, token) orelse return;
        const slot = &u.marks[u.o.homes[@backingInt(at.buffer)].file][at.token];
        if (slot.* == Mark.unknown) slot.* = Mark.typed;
    }

    fn number(u: *Uses, d: Def) !u32 {
        const e = try u.numbers.getOrPut(u.a, d);
        if (!e.found_existing) {
            e.value_ptr.* = @intCast(u.targets.items.len);
            try u.targets.append(u.a, d);
        }
        return e.value_ptr.*;
    }

    pub fn identifier(u: *const Uses, b: ids.Buffer, token: u32) ?ids.Span {
        const tag = u.o.c.view(b).tokens.tags[token];
        return if (tokens.isIdentLike(tag) or tag == .int_lit) u.written(b, token) else null;
    }

    /// Where a person wrote the token for the item that has it. Null for what a macro added.
    pub fn source(u: *const Uses, b: ids.Buffer, token: u32) ?ids.Span {
        return u.from(b, token, false);
    }

    /// `source`, or the place in the body of a macro of this crate.
    pub fn written(u: *const Uses, b: ids.Buffer, token: u32) ?ids.Span {
        return u.from(b, token, true);
    }

    fn from(u: *const Uses, b: ids.Buffer, token: u32, macros: bool) ?ids.Span {
        const c = u.o.c;
        var at: ids.Span = .{ .buffer = b, .token = token };
        while (!u.o.isSource(at.buffer)) {
            const origins = c.sources()[@backingInt(at.buffer)].tokens.origin;
            if (origins == .file) return null;
            const o = origins.at(at.token);
            switch (o.provenance) {
                .source => {},
                .definition, .expansion => if (!macros) return null,
                .invocation => return null,
            }
            if (!o.span.olderThan(at.buffer)) return null;
            at = o.span;
        }
        // A macro can give its own word the place of another one.
        const v = c.view(at.buffer).tokens;
        return if (at.token < v.tags.len and v.text.at(at.token) == c.view(b).tokens.text.at(token)) at else null;
    }

    /// What the word at a token of a file means. `unknown` where nothing said.
    pub fn meaning(
        u: *const Uses,
        file: u32,
        token: u32,
    ) union(enum) { unknown, several, typed, nothing, off, dead, item: Def } {
        return switch (u.marks[file][token]) {
            Mark.unknown => .unknown,
            Mark.several => .several,
            Mark.typed => .typed,
            Mark.nothing => .nothing,
            Mark.off => .off,
            Mark.dead => .dead,
            else => |n| .{ .item = u.targets.items[n] },
        };
    }
};

/// The item that has the name which leads to `d`. A variant or a parameter is none.
fn named(c: anytype, d: Def) ?Def {
    if (id.kindOf(c, d) != null) return d;
    if (c.column(d, .kind) == .field) return d;
    if (c.column(d, .kind) != .constructor) return null;
    const parent = c.column(d, .parent);
    return if (id.kindOf(c, parent) != null) parent else null;
}

test "rust.world a literal pasted into an old assertion keeps its local definition" {
    const t = std.testing;
    const fixture = @import("../names/places_fixture.zig");
    for (fixture.old_assertions) |case| {
        var arena = std.heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const c = try fixture.clientOf(a, case.provider, case.caller, .{ .edition = .rust2018 });
        try t.expectEqual(0, c.faults().len);
        var o = try Outline.of(a, c, "", fixture.read);
        const uses = try Uses.of(a, &o);
        const buffer = fixture.newest(c);
        const literal = mem.findScalar(tokens.Tag, c.view(buffer).tokens.tags, .int_lit) orelse
            return error.MissingLiteral;
        const written = uses.identifier(buffer, @intCast(literal));
        if (mem.find(u8, case.caller, "1;")) |offset| {
            const at = written orelse return error.MissingDefinition;
            try t.expectEqual(o.files[0].buffer, at.buffer);
            try t.expectEqual(offset, o.start(at.buffer, at.token));
        } else try t.expectEqual(null, written);
    }
}

test "rust.world a word is in the body of the local macro that wrote it" {
    const t = std.testing;
    const fixture = @import("../names/places_fixture.zig");
    const Str = []const u8;
    // Both crates begin with it, so each of its tokens has the same number in both.
    const both = "#[macro_export] macro_rules! make { () => { macro_rules! made { () => { struct S(Word); } } } }" ++
        "#[macro_export] macro_rules! plain { () => { struct S(crate::Word); } }" ++
        "#[macro_export] macro_rules! relay { () => { crate::clear!(); } }" ++
        "#[macro_export] macro_rules! give { () => { crate::take!(Word); } }" ++
        "#[rustc_macro_transparency = \"transparent\"] pub macro take($x:ident) { struct S($x); }" ++
        "#[rustc_macro_transparency = \"transparent\"] pub macro clear() { struct S(Word); } struct Word;";
    const clear_word = mem.findLast(u8, both, "Word);").?;
    for ([_]struct { call: Str, word: Str = "Word", written: ?usize = null, captured: bool = false }{
        .{ .call = "make!(); made!();", .written = mem.find(u8, both, "Word);").? },
        .{ .call = "clear!();", .written = clear_word },
        .{ .call = "provider::relay!();", .written = clear_word },
        .{ .call = "give!();", .written = mem.find(u8, both, "take!(Word)").? + "take!(".len },
        .{ .call = "provider::give!();" },
        .{ .call = "take!(Word);", .written = both.len + "take!(".len, .captured = true },
        .{ .call = "provider::make!(); made!();" },
        .{ .call = "provider::plain!();", .word = "crate" },
        .{ .call = "provider::clear!();" },
    }) |case| {
        errdefer std.debug.print("{s}\n", .{case.call});
        var arena = std.heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const c = try fixture.client(a, both, try mem.concat(a, u8, &.{ both, case.call }));
        try t.expectEqual(0, c.faults().len);
        var o: Outline = try .of(a, c, "", fixture.read);
        const u: Uses = try .of(a, &o);
        const last = fixture.newest(c);
        const v = c.view(last);
        const n: u32 = for (0..v.tokens.tags.len) |i| {
            if (mem.eql(u8, v.word(@intCast(i)), case.word)) break @intCast(i);
        } else return error.NoSuchWord;
        const written = u.written(last, n);
        try t.expectEqual(written, u.identifier(last, n));
        if (case.written) |offset| {
            const at = written orelse return error.MissingDefinition;
            try t.expectEqual(o.files[0].buffer, at.buffer);
            try t.expectEqual(offset, o.start(at.buffer, at.token));
        } else try t.expectEqual(null, written);
        try t.expectEqual(if (case.captured) written else null, u.source(last, n));
    }
}
