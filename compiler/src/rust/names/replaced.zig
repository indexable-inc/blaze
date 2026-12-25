//! Derives in front of an attribute macro. They describe the item as it stood there, but the
//! macro's answer takes its place, so no definition is left to read. They run on definitions
//! that exist only for that long: no table, importer or later stage ever sees one.
const std = @import("std");
const ids = @import("../ids.zig");
const tree = @import("../syntax/tree.zig");
const Tokens = @import("../syntax/tokens.zig").Tokens;
const defs = @import("defs.zig");
const attrs = @import("attrs.zig");
const proc = @import("proc.zig");
const Crate = @import("crate.zig").Crate;
const known = @import("../symbols.zig").known;
const Def = ids.Def;
const Place = defs.Place;

pub const Item = struct {
    snapshot: Crate.Snapshot,
    scope: Def,
    place: Place,
    /// Its attributes, with every `cfg_attr` replaced by what it gave.
    places: []const Place,
    /// The attribute whose macro replaced it. Only the derives before it are run here.
    by: Place,
};

/// Whether a derive can stand on the item at `p`.
pub fn derivable(c: *const Crate, p: Place) bool {
    return switch (c.ast(p.buffer).tag(p.node)) {
        .item_struct, .item_enum, .item_union => true,
        else => false,
    };
}

pub fn run(c: *Crate, walk: anytype, x: Item) !void {
    var held: Held(@TypeOf(walk)) = .{ .c = c, .walk = walk, .item = x };
    {
        const current = c.current;
        c.current = x.snapshot;
        defer c.current = current;
        var ghost: Ghost = .{ .c = c, .first = c.rows.len };
        defer ghost.close();
        const d = try ghost.open(x);
        const before = for (x.places, 0..) |at, i| {
            if (std.meta.eql(at, x.by)) break x.places[0..i];
        } else return error.InvalidDeriveTarget;
        try @import("builtin/derive.zig").each(c, &held, d, before);
    }
    try c.replaced.put(c.a, x.place, try c.a.dupe(Place, x.places));
    for (held.outputs.items) |out| {
        const target: ids.Buffer = @fromBackingInt(@as(u32, @intCast(c.buffers.items.len)));
        for (out.direct) |bound| try c.direct.put(c.a, .{ .buffer = target, .token = bound.token }, bound.def);
        try walk.derived(out.scope, out.at, out.tokens);
    }
}

const Bound = struct { token: u32, def: Def };
const Output = struct { scope: Def, at: Place, tokens: Tokens, direct: []const Bound };

/// What the derives give waits until the definitions they read are gone.
fn Held(comptime Walk: type) type {
    return struct {
        const Self = @This();
        c: *Crate,
        walk: Walk,
        item: Item,
        outputs: std.ArrayList(Output) = .empty,

        pub fn derived(h: *Self, scope: Def, at: Place, tokens: Tokens) !void {
            const c = h.c;
            // A derive binds names in the buffer it expects next. All of them expect the same one here.
            const target: ids.Buffer = @fromBackingInt(@as(u32, @intCast(c.buffers.items.len)));
            var direct: std.ArrayList(Bound) = .empty;
            for (0..tokens.tags.len) |i| {
                const token: u32 = @intCast(i);
                if (c.direct.fetchRemove(.{ .buffer = target, .token = token })) |e| {
                    try direct.append(c.work, .{ .token = token, .def = e.value });
                }
            }
            try h.outputs.append(c.work, .{ .scope = scope, .at = at, .tokens = tokens, .direct = direct.items });
            // `#[default]` is the one helper that a derive of the compiler leaves on the parts of an item.
            try proc.give(c, h.item.by, &.{known("default")});
        }

        pub fn derive(h: *Self, d: Def, at: Place, macro: Def, site: Tokens.Origin) !bool {
            const helpers = proc.helpersOf(h.c, macro) orelse return false;
            try proc.give(h.c, h.item.by, helpers);
            try h.walk.queueDerive(d, at, macro, site);
            return true;
        }
    };
}

const Ghost = struct {
    c: *Crate,
    first: usize,

    fn open(g: *Ghost, x: Item) !Def {
        const t = g.c.ast(x.place.buffer);
        const y: struct { kind: defs.Kind, name: tree.Token, generics: tree.Index } = switch (t.get(x.place.node)) {
            .item_struct => |s| .{ .kind = .struct_, .name = s.name, .generics = s.generics },
            .item_union => |s| .{ .kind = .union_, .name = s.name, .generics = s.generics },
            .item_enum => |s| .{ .kind = .enum_, .name = s.name, .generics = s.generics },
            else => return error.InvalidDeriveTarget,
        };
        const d = try g.add(y.kind, g.c.symbol(x.place, y.name), x.scope, x.place, x.places);
        if (y.generics != .none) try g.parts(d, x.place.buffer, t.as(.generics, y.generics).params);
        switch (t.get(x.place.node)) {
            inline .item_struct, .item_union => |s| try g.parts(d, x.place.buffer, proc.fields(t, s.data)),
            .item_enum => |s| try g.parts(d, x.place.buffer, s.variants),
            else => unreachable,
        }
        return d;
    }

    fn add(g: *Ghost, kind: defs.Kind, name: ids.Symbol, parent: Def, at: Place, places: []const Place) !Def {
        return g.c.add(.{
            .kind = kind,
            .name = name,
            .parent = parent,
            .place = at,
            .vis = .public,
        }, .{ .places = places });
    }

    fn parts(g: *Ghost, parent: Def, buffer: ids.Buffer, list: tree.List) anyerror!void {
        const c = g.c;
        const t = c.ast(buffer);
        for (0..list.len) |i| {
            // Deciding a `cfg_attr` adds nodes, which can move the lists.
            const p: Place = .{ .buffer = buffer, .node = t.list(list)[i] };
            const x: struct {
                kind: defs.Kind,
                name: ?tree.Token,
                attrs: tree.List,
                inside: tree.List = .{},
            } = switch (t.get(p.node)) {
                .field => |y| .{ .kind = .field, .name = y.name.unwrap(), .attrs = y.attrs },
                .variant => |y| .{
                    .kind = .variant,
                    .name = y.name,
                    .attrs = y.attrs,
                    .inside = proc.fields(t, y.data),
                },
                .param_type => |y| .{ .kind = .param_type, .name = y.name, .attrs = y.attrs },
                .param_const => |y| .{ .kind = .param_const, .name = y.name, .attrs = y.attrs },
                .param_lifetime => |y| .{ .kind = .param_lifetime, .name = y.name, .attrs = y.attrs },
                else => return error.InvalidDeriveTarget,
            };
            const places = try attrs.decided(c, p, x.attrs) orelse {
                try c.inactive.put(c.work, p, {});
                continue;
            };
            const name = if (x.name) |token| c.symbol(p, token) else .empty;
            const d = try g.add(x.kind, name, parent, p, places);
            switch (x.kind) {
                .param_type, .param_const, .param_lifetime => try c.params.put(
                    c.work,
                    .{ .owner = parent, .name = name },
                    d,
                ),
                else => {},
            }
            try g.parts(d, buffer, x.inside);
        }
    }

    fn close(g: *Ghost) void {
        const c = g.c;
        for (g.first..c.rows.len) |i| {
            const row = c.rows.get(i);
            c.owners.forget(row.place);
            _ = c.params.remove(.{ .owner = row.parent, .name = row.name });
        }
        c.rows.shrinkRetainingCapacity(g.first);
        c.sites.shrinkRetainingCapacity(g.first);
        c.metadata.shrinkRetainingCapacity(g.first);
    }
};

test "rust.names derives of the compiler before an attribute macro bind their own names" {
    const t = std.testing;
    const front = @import("crate.zig");
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const syms = try a.create(front.Symbols);
    try syms.init(a);
    defer syms.deinit();
    const m = try a.create(Crate);
    m.* = try front.build(a, .{ .symbols = syms, .id = @fromBackingInt(0), .name = "m", .file = proc.Fake.macros ++
        \\
        \\#[lang = "sized"] pub trait Size {}
        \\#[rustc_diagnostic_item = "Clone"] pub trait Dup { fn dup(&self) -> Self; }
        \\#[rustc_diagnostic_item = "Default"] pub trait Init { fn init() -> Self; }
        \\#[rustc_builtin_macro(Clone)] pub macro Copied($t:tt) {}
        \\#[rustc_builtin_macro(Default, attributes(default))] pub macro Made($t:tt) {}
    , .read = proc.Fake.read, .edition = .rust2021 });
    try t.expectEqual(0, m.faults().len);
    var fake: proc.Fake = .{ .a = a };
    const source =
        "pub trait Tr { type X; } #[derive(m::Copied, m::Made)] #[m::wrap] pub enum E<T: Tr> { #[default] A, B(T::X) } pub struct After;";
    const c = try front.build(a, .{
        .symbols = syms,
        .id = @fromBackingInt(1),
        .name = "sample",
        .file = source,
        .read = proc.Fake.read,
        .edition = .rust2021,
        .deps = &.{.{ .name = "m", .crate = m }},
        .expander = .{ .context = &fake, .run = proc.Fake.run },
    });
    for (c.faults()) |f| std.debug.print("{t} {s}\n", .{ f.code, f.text });
    try t.expectEqual(0, c.faults().len);
    var enums: u32 = 0;
    var impls: std.ArrayList([]const u8) = .empty;
    for (0..c.rows.len) |i| {
        const row = c.row(try Def.init(c.options.id, @intCast(i)));
        if (row.kind == .enum_) enums += 1;
        if (row.kind != .impl) continue;
        const x = c.ast(row.place.buffer).as(.item_impl, row.place.node);
        const trait = c.path(.{ .buffer = row.place.buffer, .node = x.trait }).?.res.def;
        try impls.append(a, c.text(c.column(trait, .name)));
        const self = c.ast(row.place.buffer).as(.ty_path, x.self).path;
        const target = c.path(.{ .buffer = row.place.buffer, .node = self }).?.res.def;
        try t.expectEqual(target, c.lookup(c.table.root, .types, try c.symbols.intern("E")).?.def);
    }
    try t.expectEqual(1, enums);
    try t.expectEqual(2, impls.items.len);
    try t.expectEqualStrings("Dup", impls.items[0]);
    try t.expectEqualStrings("Init", impls.items[1]);
}
