//! The items of one crate, with where each stands and which macro call made it. A person wrote the `source` buffers;
//! all others are what a macro gave, whose items have no text of their own.
const std = @import("std");
const ids = @import("../ids.zig");
const paths = @import("../paths.zig");
const tree = @import("../syntax/tree.zig");
const defs = @import("../names/defs.zig");
const extent = @import("../names/extent.zig");
const id = @import("id.zig");
const comment = @import("../syntax/source.zig").comment;
const Read = @import("../names/modules.zig").Read;
const Crate = @import("../names/crate.zig").Crate;
const Map = @import("../map.zig").Map;
const Def = ids.Def;
const Place = defs.Place;
const Extent = extent.Extent;
const A = std.mem.Allocator;
const S = []const u8;
const ArrayList = std.ArrayList;
const fmt = std.fmt;
const mem = std.mem;

pub const none = std.math.maxInt(u32);

pub const Definition = struct {
    id: S,
    kind: id.Kind,
    /// Into `Outline.definitions`, like `maker`. `none` for the crate itself.
    parent: u32 = none,
    name: S,
    /// `none` for a macro call.
    def: Def = .none,
    place: Place,
    extent: Extent,
    /// The macro call that made it, or the item whose derive did.
    maker: u32 = none,
};

pub const File = struct { path: S, bytes: S, buffer: ids.Buffer };

/// What was not turned into a definition, or not in full.
pub const Unread = struct { id: S, why: S, file: u32 = none, span: [2]u32 = .{ 0, 0 } };

/// Of one buffer.
const Home = struct {
    /// Into `Outline.files`, or `none` for what a macro gave.
    file: u32 = none,
    /// The item that has the tokens which no item here has.
    base: u32 = none,
    /// The call that made it stands where only that item sees.
    inside: bool = false,
    /// The innermost item of each token. Empty when `base` has them all.
    of: []u32 = &.{},
    /// In a source file, where a person called the first macro that led here.
    outer: ?Place = null,
};

pub const Outline = struct {
    a: A,
    c: *const Crate,
    names: id.Ids,
    files: []const File = &.{},
    homes: []Home = &.{},
    /// By file, then position. What a macro made follows its call.
    definitions: []Definition = &.{},
    by_def: Map(Def, u32) = .empty,
    unread: ArrayList(Unread) = .empty,
    /// What `cfg` turned off, in `Outline.files`. Its words mean nothing.
    off: ArrayList(struct { file: u32, extent: Extent }) = .empty,

    /// Files are shown from `dir`. `a` keeps all of it.
    pub fn of(a: A, c: *const Crate, dir: S, read: Read) !Outline {
        var o: Outline = .{ .a = a, .c = c, .names = .{ .a = a, .of = c } };
        try o.sources(dir, read);
        var scratch: std.heap.ArenaAllocator = .init(a);
        defer scratch.deinit();
        var found: ArrayList(Definition) = .empty;
        const rows = c.rows.slice();
        for (rows.items(.place), 0..) |place, i| {
            const d = try Def.init(c.options.id, @intCast(i));
            const kind = id.kindOf(c, d) orelse continue;
            const x = try extent.of(scratch.allocator(), c.ast(place.buffer), c.view(place.buffer), place.node);
            _ = scratch.reset(.{ .retain_with_limit = @import("../../fast/arena.zig").scratch_kept });
            try found.append(a, .{
                .id = try o.names.get(d),
                .kind = kind,
                .name = nameOf(c, d),
                .def = d,
                .place = place,
                .extent = x,
            });
        }
        try o.calls(&found, scratch.allocator());
        try o.arrange(found.items);
        try o.attribute();
        return o;
    }

    /// What a database that takes the records relies on: ids are unique, spans of a file nest or are apart, and the
    /// text at a span is the item's. Null when it holds, else what does not.
    pub fn broken(o: *const Outline) !?S {
        var ids_seen: std.StringHashMapUnmanaged(void) = .empty;
        defer ids_seen.deinit(o.a);
        var open: ArrayList(struct { file: u32, end: u32 }) = .empty;
        defer open.deinit(o.a);
        for (o.definitions) |*x| {
            if ((try ids_seen.getOrPut(o.a, x.id)).found_existing) {
                return try fmt.allocPrint(o.a, "two items have the id {s}", .{x.id});
            }
            const file = o.homes[@backingInt(x.place.buffer)].file;
            if (file == none or x.parent == none) continue;
            const at = o.span(x.place.buffer, x.extent);
            const bytes = o.files[file].bytes;
            while (open.items.len != 0 and (open.getLast().file != file or open.getLast().end <= at[0])) _ = open.pop();
            if (at[0] >= at[1] or at[1] > bytes.len or (open.items.len != 0 and at[1] > open.getLast().end))
                return try fmt.allocPrint(o.a, "the span {d}..{d} of {s} is not inside the one around it", .{
                    at[0],
                    at[1],
                    x.id,
                });
            try open.append(o.a, .{ .file = file, .end = at[1] });
            const v = o.c.view(x.place.buffer);
            for ([_]?u32{ x.extent.first, if (x.extent.name.unwrap()) |n| @backingInt(n) else null }) |token| {
                const n = token orelse continue;
                const text = o.spelling(x.place.buffer, n);
                switch (v.tokens.tags[n]) {
                    .doc_outer, .doc_inner => continue,
                    else => {},
                }
                if (!mem.endsWith(u8, text, v.word(n))) {
                    return try fmt.allocPrint(o.a, "the text of {s} has `{s}` where its source has `{s}`", .{
                        x.id,
                        text,
                        v.word(n),
                    });
                }
            }
        }
        return null;
    }

    fn sources(o: *Outline, dir: S, read: Read) !void {
        const c = o.c;
        o.homes = try o.a.alloc(Home, c.sources().len);
        var files: ArrayList(File) = .empty;
        for (o.homes, c.sources(), 0..) |*home, *source, i| {
            home.* = .{};
            const b: ids.Buffer = @fromBackingInt(@as(u32, @intCast(i)));
            // Its own `#![cfg]` turned the file off.
            if (source.from == .file and c.owners.get(.{ .buffer = b, .node = rootOf(c.ast(b)) }) == null) continue;
            if (c.texts.getPtr(b)) |text| {
                if (source.from == .file or paths.below(dir, text.file) != null) {
                    home.file = 0;
                    try files.append(o.a, .{
                        .path = try paths.slashed(o.a, try paths.shown(o.a, dir, text.file)),
                        .bytes = try text.read(o.a, read),
                        .buffer = b,
                    });
                    continue;
                }
            }
            const by = source.from.call;
            if (@backingInt(by.buffer) >= i) return error.ExpansionTraceOrder;
            home.outer = if (o.isSource(by.buffer)) by else o.homes[@backingInt(by.buffer)].outer;
        }
        mem.sort(File, files.items, {}, struct {
            fn before(_: void, x: File, y: File) bool {
                return switch (mem.order(u8, x.path, y.path)) {
                    .lt => true,
                    .gt => false,
                    .eq => @backingInt(x.buffer) < @backingInt(y.buffer),
                };
            }
        }.before);
        for (files.items, 0..) |f, i| o.homes[@backingInt(f.buffer)].file = @intCast(i);
        o.files = files.items;
    }

    pub fn isSource(o: *const Outline, b: ids.Buffer) bool {
        return o.homes[@backingInt(b)].file != none;
    }

    /// The macro calls that stand as items or that made one, and what no walk of the crate came to.
    fn calls(o: *Outline, found: *ArrayList(Definition), scratch: A) !void {
        const c = o.c;
        var have: Map(Place, void) = .empty;
        defer have.deinit(o.a);
        // Attributes in the source that gave items.
        var makers: Map(ids.Buffer, ArrayList(u32)) = .empty;
        const rows = found.items.len;
        var replaced: Map(Place, void) = .empty;
        defer replaced.deinit(o.a);
        for (c.sources()) |source| switch (source.from) {
            .file => {},
            .call => |by| try replaced.put(o.a, by, {}),
        };
        for (0..rows) |i| {
            const place = found.items[i].place;
            try have.put(o.a, place, {});
            const outer = o.homes[@backingInt(place.buffer)].outer orelse continue;
            if ((try have.getOrPut(o.a, outer)).found_existing) continue;
            const t = c.ast(outer.buffer);
            switch (t.tag(outer.node)) {
                .item_macro_call, .stmt_macro, .expr_macro, .ty_macro, .pat_macro => try found.append(
                    o.a,
                    try o.call(scratch, outer),
                ),
                else => {
                    const e = try makers.getOrPutValue(o.a, outer.buffer, .empty);
                    try e.value_ptr.append(o.a, @backingInt(t.token(outer.node)));
                },
            }
        }
        for (o.files, 0..) |f, file| {
            const t = c.ast(f.buffer);
            const v = c.view(f.buffer);
            const all_off = c.inactive.contains(.{ .buffer = f.buffer, .node = rootOf(t) });
            var lost: ArrayList(struct { place: Place, extent: Extent }) = .empty;
            var parts: ArrayList(Extent) = .empty;
            for (0..t.len()) |i| {
                const place: Place = .{ .buffer = f.buffer, .node = @fromBackingInt(@as(u32, @intCast(i))) };
                switch (t.tag(place.node)) {
                    .item_macro_call => {
                        if (have.contains(place)) continue;
                        if (!all_off and !c.inactive.contains(place)) {
                            try found.append(o.a, try o.call(scratch, place));
                            continue;
                        }
                    },
                    .item_use,
                    .item_mod,
                    .item_extern_crate,
                    .item_foreign_mod,
                    .item_fn,
                    .item_struct,
                    .item_union,
                    .item_enum,
                    .item_trait,
                    .item_trait_alias,
                    .item_impl,
                    .item_type,
                    .item_const,
                    .item_static,
                    .item_macro_rules,
                    .item_macro,
                    .item_reuse,
                    .item_global_asm,
                    => if (have.contains(place)) continue,
                    // What an attribute's macro replaced is still there, in another buffer.
                    else => {
                        if (all_off or
                            place.node == rootOf(t) or
                            !c.inactive.contains(place) or
                            replaced.contains(place))
                        {
                            continue;
                        }
                        try parts.append(o.a, try extent.part(scratch, t, v, place.node));
                        continue;
                    },
                }
                try lost.append(o.a, .{ .place = place, .extent = try extent.of(scratch, t, v, place.node) });
            }
            for (parts.items) |x| {
                for (lost.items) |y| {
                    if (y.extent.first <= x.first and x.end <= y.extent.end) break;
                } else for (parts.items) |y| {
                    if (!std.meta.eql(x, y) and y.first <= x.first and x.end <= y.end) break;
                } else {
                    try o.off.append(o.a, .{ .file = @intCast(file), .extent = x });
                    try o.unread.append(o.a, .{
                        .id = try id.text(o.a, v, x.first, @min(x.end, x.first + 12)),
                        .why = "cfg off",
                        .file = @intCast(file),
                        .span = o.span(f.buffer, x),
                    });
                }
            }
            const attributes: []const u32 = if (makers.get(f.buffer)) |x| x.items else &.{};
            for (lost.items) |x| {
                // One inside another says nothing more.
                for (lost.items) |y| {
                    if (y.place.node != x.place.node and
                        y.extent.first <= x.extent.first and
                        x.extent.end <= y.extent.end)
                    {
                        break;
                    }
                } else {
                    const name = if (x.extent.name.unwrap()) |token|
                        v.word(@backingInt(token))
                    else
                        try id.text(o.a, v, x.extent.first, @min(x.extent.end, x.extent.first + 12));
                    const maker = for (attributes) |token| {
                        if (x.extent.holds(token)) break token;
                    } else {
                        const off = all_off or c.inactive.contains(x.place);
                        if (off) try o.off.append(o.a, .{ .file = @intCast(file), .extent = x.extent });
                        try o.unread.append(o.a, .{
                            .id = name,
                            .why = if (off) "cfg off" else "not reached",
                            .file = @intCast(file),
                            .span = o.span(f.buffer, x.extent),
                        });
                        continue;
                    };
                    // `#[path::to::name(..)]`
                    var last = maker;
                    while (v.tokens.tags[last] == .pound or
                        v.tokens.tags[last] == .l_bracket or
                        v.tokens.tags[last + 1] == .colon_colon)
                    {
                        last += 1;
                    }
                    try found.append(o.a, .{
                        .id = "",
                        .kind = .call,
                        .name = try fmt.allocPrint(o.a, "{s}!{s}", .{ name, v.word(last) }),
                        .place = x.place,
                        .extent = x.extent,
                    });
                }
            }
        }
    }

    fn call(o: *Outline, scratch: A, place: Place) !Definition {
        const t = o.c.ast(place.buffer);
        const v = o.c.view(place.buffer);
        const path = switch (t.get(place.node)) {
            inline .item_macro_call, .stmt_macro, .expr_macro, .ty_macro, .pat_macro => |x| t.as(.path, x.path),
            else => unreachable,
        };
        const segments = t.list(path.segments);
        if (segments.len == 0) return error.MacroCallWithoutName;
        const name = v.word(@backingInt(t.token(segments[segments.len - 1])));
        return .{
            .id = "",
            .kind = .call,
            .name = try fmt.allocPrint(o.a, "{s}!", .{name}),
            .place = place,
            .extent = try extent.of(scratch, t, v, place.node),
        };
    }

    /// Puts them in order.
    fn arrange(o: *Outline, found: []Definition) !void {
        const Key = struct { file: u32, at: u32, made: bool, buffer: u32, first: u32, end: u32, i: u32 };
        const keys = try o.a.alloc(Key, found.len);
        defer o.a.free(keys);
        for (found, keys, 0..) |x, *k, i| {
            const home = o.homes[@backingInt(x.place.buffer)];
            const at: Place = home.outer orelse x.place;
            k.* = .{
                .file = o.homes[@backingInt(at.buffer)].file,
                .at = if (home.outer == null) x.extent.first else @backingInt(o.c.ast(at.buffer).token(at.node)),
                .made = home.outer != null,
                .buffer = @backingInt(x.place.buffer),
                .first = x.extent.first,
                .end = x.extent.end,
                .i = @intCast(i),
            };
        }
        mem.sort(Key, keys, {}, struct {
            fn before(_: void, x: Key, y: Key) bool {
                inline for (.{ "file", "at" }) |f| if (@field(x, f) != @field(y, f)) return @field(x, f) < @field(y, f);
                if (x.made != y.made) return y.made;
                if (x.buffer != y.buffer) return x.buffer < y.buffer;
                if (x.first != y.first) return x.first < y.first;
                return if (x.end != y.end) x.end > y.end else x.i < y.i;
            }
        }.before);
        o.definitions = try o.a.alloc(Definition, found.len);
        try o.by_def.ensureTotalCapacity(o.a, @intCast(found.len));
        for (keys, o.definitions, 0..) |k, *to, i| {
            to.* = found[k.i];
            if (to.def != Def.none) o.by_def.putAssumeCapacity(to.def, @intCast(i));
        }
    }

    /// Gives each token its item, and each item its parent and maker.
    fn attribute(o: *Outline) !void {
        const c = o.c;
        const inside = try o.a.alloc(ArrayList(u32), o.homes.len);
        defer o.a.free(inside);
        @memset(inside, .empty);
        for (o.definitions, 0..) |x, i| try inside[@backingInt(x.place.buffer)].append(o.a, @intCast(i));
        // Names of calls, per parent.
        var called: std.StringHashMapUnmanaged(u32) = .empty;
        // A buffer comes after the one with its call.
        for (o.homes, c.sources(), inside, 0..) |*home, *source, *list, i| {
            const b: ids.Buffer = @fromBackingInt(@as(u32, @intCast(i)));
            switch (source.from) {
                .file => home.base = o.index(c.owners.get(.{ .buffer = b, .node = rootOf(c.ast(b)) }) orelse
                    c.table.root),
                .call => |at| {
                    const token = @backingInt(c.ast(at.buffer).token(at.node));
                    home.base = o.owner(at.buffer, token);
                    home.inside = o.hidden(at.buffer, token);
                },
            }
            if (list.items.len == 0) continue;
            mem.sort(u32, list.items, o, wider);
            home.of = try o.a.alloc(u32, c.view(b).tokens.tags.len);
            @memset(home.of, home.base);
            for (list.items) |n| {
                const x = &o.definitions[n];
                const around = home.of[x.extent.first];
                x.parent = if (x.def == Def.none)
                    around
                else if (c.column(x.def, .parent) == Def.none)
                    none
                else
                    o.index(c.column(x.def, .parent));
                if (home.outer) |outer| {
                    const t = c.ast(outer.buffer);
                    // The first token of a file can lie in an item of it.
                    x.maker = if (outer.node == rootOf(t))
                        o.index(c.table.root)
                    else
                        o.owner(outer.buffer, @backingInt(t.token(outer.node)));
                }
                @memset(home.of[x.extent.first..x.extent.end], n);
                if (x.def != Def.none) continue;
                const name = try fmt.allocPrint(o.a, "{s}::{s}", .{ o.definitions[around].id, x.name });
                const e = try called.getOrPutValue(o.a, name, 0);
                e.value_ptr.* += 1;
                x.id = if (e.value_ptr.* == 1) name else try fmt.allocPrint(o.a, "{s}#{d}", .{ name, e.value_ptr.* });
            }
        }
    }

    fn wider(o: *Outline, x: u32, y: u32) bool {
        const l = o.definitions[x].extent;
        const r = o.definitions[y].extent;
        if (l.first != r.first) return l.first < r.first;
        return if (l.end != r.end) l.end > r.end else x < y;
    }

    /// The definition that `d` of this crate is a part of.
    pub fn index(o: *const Outline, d: Def) u32 {
        return o.by_def.get(id.itemOf(o.c, d)).?;
    }

    /// The innermost item around a token, or around the call that made it.
    pub fn owner(o: *const Outline, b: ids.Buffer, token: u32) u32 {
        const home = o.homes[@backingInt(b)];
        return if (home.of.len == 0) home.base else home.of[token];
    }

    /// Whether nobody but its item sees what a token says.
    pub fn hidden(o: *const Outline, b: ids.Buffer, token: u32) bool {
        const x = o.definitions[o.owner(b, token)];
        if (x.place.buffer == b and x.extent.holds(token)) return token >= x.extent.body;
        return o.homes[@backingInt(b)].inside;
    }

    /// The bytes from the first token of `x` to the end of its last.
    pub fn span(o: *const Outline, b: ids.Buffer, x: Extent) [2]u32 {
        return .{ o.start(b, x.first), o.start(b, x.end - 1) + @as(u32, @intCast(o.spelling(b, x.end - 1).len)) };
    }

    pub fn start(o: *const Outline, b: ids.Buffer, token: u32) u32 {
        return o.c.view(b).tokens.starts.?.at(token);
    }

    /// A token as it is written in its file.
    pub fn spelling(o: *const Outline, b: ids.Buffer, token: u32) S {
        const v = o.c.view(b);
        const bytes = o.files[o.homes[@backingInt(b)].file].bytes;
        const at = o.start(b, token);
        return switch (v.tokens.tags[token]) {
            .doc_outer, .doc_inner => comment(bytes, at),
            .raw_ident => bytes[at..][0 .. v.word(token).len + 2],
            .eof => "",
            else => bytes[at..][0..v.word(token).len],
        };
    }
};

/// The node that all others of a file are in.
fn rootOf(t: *const tree.Tree) tree.Index {
    return @fromBackingInt(@as(u32, @intCast(mem.findScalar(tree.Tag, t.kept.tags, .root) orelse 0)));
}

fn nameOf(c: *const Crate, d: Def) S {
    const name = c.column(d, .name);
    return if (c.column(d, .parent) == Def.none) "crate" else c.text(name);
}
