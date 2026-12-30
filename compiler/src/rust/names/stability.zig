//! Library items that a crate names without the feature they need (E0658).
const std = @import("std");
const ids = @import("../ids.zig");
const tree = @import("../syntax/tree.zig");
const defs = @import("defs.zig");
const tt = @import("tt.zig");
const Crate = @import("crate.zig").Crate;
const Start = @import("imports.zig").Start;
const Def = ids.Def;
const ArrayList = std.ArrayList;
const Allocator = std.mem.Allocator;
const IdMap = @import("../map.zig").Map;

pub const Use = struct { place: defs.Place, item: Def, feature: ids.Symbol };

pub const Newer = struct {
    origin: defs.Origin,
    since: [3]u16,
    requested: [3]u16,

    pub fn message(n: Newer, a: Allocator, name: []const u8) ![]const u8 {
        return std.fmt.allocPrint(a, "`{s}` requires Rust {d}.{d}.{d}. This check requested --rust-version {d}.{d}.{d}", .{
            name,           n.since[0], n.since[1], n.since[2], n.requested[0], n.requested[1],
            n.requested[2],
        });
    }
};

/// The first segment that needs a newer library. A named import is
/// checked where it is written, so its local alias needs no further check.
pub fn checkPath(c: *Crate, at: defs.Place, names: []const ids.Symbol, route: []const Def) !void {
    const t = c.ast(at.buffer);
    for (route, names, 0..) |item, name, i| {
        if (item == Def.none or item.owner() == c.options.id) continue;
        const token = switch (t.get(at.node)) {
            .path => |p| t.token(t.list(p.segments)[i]),
            .use_tree => t.token(at.node),
            else => unreachable,
        };
        const n = newer(c, item, at, token) orelse continue;
        if (!c.home(item).enables(try c.intern("staged_api"))) continue;
        return c.issues.append(c.a, .{
            .place = at,
            .token = token,
            .code = .compile_error,
            .text = try n.message(c.a, c.text(name)),
        });
    }
}

pub fn associated(c: *const Crate, item: Def, at: defs.Place) ?Newer {
    if (at.node == .none) return null;
    return newer(c, item, at, associatedToken(c.ast(at.buffer), at.node) orelse return null);
}

/// The name of the method or associated item that an expression uses.
fn associatedToken(t: *const tree.Tree, node: tree.Index) ?tree.Token {
    return switch (t.get(node)) {
        .expr_method => |method| method.name,
        .expr_path => |expr| blk: {
            const segments = t.list(t.as(.path, expr.path).segments);
            break :blk if (segments.len == 0) null else t.token(segments[segments.len - 1]);
        },
        else => null,
    };
}

/// Whether an expression uses a method or associated item that the crate itself does not name, so that none is too new
/// for its `rust_version`. No matter without one.
pub fn supplied(c: *const Crate, at: defs.Place, arguments: *Arguments) !bool {
    if (c.options.rust_version == null) return false;
    const token = associatedToken(c.ast(at.buffer), at.node) orelse return false;
    return !(marked(c, at.buffer, token) orelse try arguments.hold(c, at.buffer, token));
}

/// Whether the crate itself wrote a token, as far as its marks say. In `foreign!(x.m())` the method belongs to the
/// caller, in `foreign!(x)` the macro can supply its own. Null where only the arguments of the call tell the two apart.
fn marked(c: *const Crate, buffer: ids.Buffer, token: tree.Token) ?bool {
    const source = &c.sources()[@backingInt(buffer)];
    if (source.from == .file) return true;
    if (c.fromOutside(buffer, @backingInt(token))) return false;
    return if (source.tokens.context(@backingInt(token)) != .root) true else null;
}

fn newer(c: *const Crate, item: Def, at: defs.Place, token: tree.Token) ?Newer {
    const requested = c.options.rust_version orelse return null;
    if (item.owner() == c.options.id) return null;
    const since = switch (c.stability(item)) {
        .stable => |v| v orelse return null,
        else => return null,
    };
    if (std.mem.order(u16, &since, &requested) != .gt) return null;
    if (!(marked(c, at.buffer, token) orelse passed(c, at.buffer, token))) return null;
    return .{ .origin = .{ .place = at, .token = token }, .since = since, .requested = requested };
}

/// Unstable library paths of `c`, imports last. Methods and associated
/// items are named by types, so the body check answers for those.
pub fn uses(a: Allocator, c: *const Crate, out: *ArrayList(Use)) !void {
    for (c.sources(), 0..) |*source, b| {
        for (0..source.tree.len()) |i| {
            const tag = source.tree.tag(@fromBackingInt(@as(u32, @intCast(i))));
            if (tag != .path and tag != .use_tree) continue;
            const place: defs.Place = .{
                .buffer = @fromBackingInt(@as(u32, @intCast(b))),
                .node = @fromBackingInt(@as(u32, @intCast(i))),
            };
            const r = c.path(place) orelse continue;
            if (r.res != .def) continue;
            if (c.needs(r.res.def)) |feature| {
                try note(a, c, out, place, r.res.def, feature);
            } else if (tag == .path) {
                const path = source.tree.as(.path, place.node);
                if (path.segments.len < 2 or r.unresolved >= path.segments.len) continue;
                const names = try a.alloc(ids.Symbol, path.segments.len - r.unresolved);
                for (names, source.tree.list(path.segments)[0..names.len]) |*name, n| {
                    name.* = c.symbol(place, source.tree.token(n));
                }
                try through(a, c, out, place, r.res.def, c.owners.get(place) orelse continue, names, c.start(place));
            }
        }
    }
    for (c.rows.items(.kind), c.rows.items(.place), 0..) |kind, place, i| {
        if (kind != .use or c.ast(place.buffer).tag(place.node) != .item_use) continue;
        const root = c.ast(place.buffer).as(.item_use, place.node).tree;
        try imports(
            a,
            c,
            out,
            try Def.init(c.options.id, @intCast(i)),
            .{ .buffer = place.buffer, .node = root },
            &.{},
            .scope,
        );
    }
}

fn imports(
    a: Allocator,
    c: *const Crate,
    out: *ArrayList(Use),
    owner: Def,
    place: defs.Place,
    before: []const ids.Symbol,
    above: Start,
) !void {
    const t = c.ast(place.buffer);
    const use = t.as(.use_tree, place.node);
    var names = before;
    var start = above;
    if (use.prefix != .none) {
        const path = t.as(.path, use.prefix);
        if (before.len == 0 and start == .scope) start = c.useStart(.{ .buffer = place.buffer, .node = use.prefix });
        const all = try a.alloc(ids.Symbol, before.len + path.segments.len);
        @memcpy(all[0..before.len], before);
        for (all[before.len..], t.list(path.segments)) |*name, n| name.* = c.symbol(place, t.token(n));
        names = all;
    }
    for (t.list(use.children)) |child| {
        try imports(a, c, out, owner, .{ .buffer = place.buffer, .node = child }, names, start);
    }
    const r = c.path(place) orelse return;
    if (r.res != .def or c.needs(r.res.def) != null) return;
    try through(a, c, out, place, r.res.def, owner, names, start);
}

/// A stable item does not make the unstable modules before it usable.
fn through(
    a: Allocator,
    c: *const Crate,
    out: *ArrayList(Use),
    place: defs.Place,
    item: Def,
    owner: Def,
    names: []const ids.Symbol,
    start: Start,
) !void {
    if (item.owner() == c.options.id or attribute(c, item, "rustc_allowed_through_unstable_modules") != null) return;
    for (1..names.len) |n| {
        // `$crate` and other marked names stand in library macros, which their own crate judges.
        const r = c.table.resolve(c.scope(owner), .types, names[0..n], start) orelse return;
        if (r.res != .def or r.unresolved != 0) return;
        if (c.needs(r.res.def)) |feature| return note(a, c, out, place, r.res.def, feature);
    }
}

fn note(a: Allocator, c: *const Crate, out: *ArrayList(Use), place: defs.Place, item: Def, feature: ids.Symbol) !void {
    if (allowed(c, place, c.ast(place.buffer).token(place.node), feature)) return;
    try out.append(a, .{ .place = place, .item = item, .feature = feature });
}

/// Whether a library macro wrote the token and may use `feature` in the caller.
pub fn allowed(c: *const Crate, at: defs.Place, token: tree.Token, feature: ids.Symbol) bool {
    const source = &c.sources()[@backingInt(at.buffer)];
    if (source.from == .file) return false;
    // A builtin names this definition itself.
    if (c.direct.contains(.{ .buffer = at.buffer, .token = @backingInt(token) })) return true;
    const call = source.from.call;
    const t = c.ast(call.buffer);
    switch (t.get(call.node)) {
        // What `#[global_allocator]` and `#[alloc_error_handler]` write stands at the item. Its tokens take the item's
        // context, which names the macro that wrote the item if one did, and that macro did not write the shim.
        .item_static, .item_fn => return true,
        else => {},
    }
    const context = @backingInt(c.view(at.buffer).tokens.context(@backingInt(token)));
    if (context != 0 and context <= c.contexts.items.len) {
        return allows(c, c.contexts.items[context - 1].macro, feature);
    }
    if (passed(c, at.buffer, token)) return false;
    // An unmarked token is the caller's own, or output of a builtin. A builtin
    // attribute repeats only what the item itself holds.
    const path = switch (t.get(call.node)) {
        .attr => return true,
        inline .item_macro_call, .ty_macro, .pat_macro, .stmt_macro, .expr_macro => |x| x.path,
        else => return false,
    };
    const r = c.path(.{ .buffer = call.buffer, .node = path }) orelse return false;
    if (r.res != .def) return false;
    return c.home(r.res.def).metadata.items[r.res.def.index].builtin != null and allows(c, r.res.def, feature);
}

/// Whether an expansion holds this token because the call's arguments do.
fn passed(c: *const Crate, buffer: ids.Buffer, token: tree.Token) bool {
    const source = &c.sources()[@backingInt(buffer)];
    const i = @backingInt(token);
    if (source.tokens.origin == .file) return false;
    const span = source.tokens.origin.at(i).span;
    const args = argumentsOf(c, source.from.call) orelse return false;
    const v = c.view(source.from.call.buffer);
    for (@backingInt(args.start)..@backingInt(args.end)) |n| {
        if (std.meta.eql(v.origin(@intCast(n)).span, span)) return v.tokens.text.at(n) == source.tokens.text.at(i);
    }
    return false;
}

fn argumentsOf(c: *const Crate, call: defs.Place) ?tree.Range {
    return switch (c.ast(call.buffer).get(call.node)) {
        inline .item_macro_call, .ty_macro, .pat_macro, .stmt_macro, .expr_macro => |x| x.args,
        else => null,
    };
}

/// Answers as `passed` for many tokens: it reads the arguments of a call once, and not for each token.
pub const Arguments = struct {
    arena: std.heap.ArenaAllocator,
    calls: IdMap(Call, IdMap(ids.Span, ids.Symbol)) = .empty,

    const Call = struct { crate: ids.Crate, place: defs.Place };

    pub fn init(backing: Allocator) Arguments {
        return .{ .arena = .init(backing) };
    }

    pub fn deinit(x: *Arguments) void {
        x.arena.deinit();
    }

    fn hold(x: *Arguments, c: *const Crate, buffer: ids.Buffer, token: tree.Token) !bool {
        const source = &c.sources()[@backingInt(buffer)];
        if (source.tokens.origin == .file) return false;
        const call = source.from.call;
        const a = x.arena.allocator();
        const known = try x.calls.getOrPut(a, .{ .crate = c.options.id, .place = call });
        if (!known.found_existing) {
            known.value_ptr.* = .empty;
            const v = c.view(call.buffer);
            if (argumentsOf(c, call)) |args| {
                for (@backingInt(args.start)..@backingInt(args.end)) |n| {
                    const first = try known.value_ptr.getOrPut(a, v.origin(@intCast(n)).span);
                    if (!first.found_existing) first.value_ptr.* = v.tokens.text.at(n);
                }
            }
        }
        const i = @backingInt(token);
        return known.value_ptr.get(source.tokens.origin.at(i).span) == source.tokens.text.at(i);
    }
};

fn allows(c: *const Crate, macro: Def, feature: ids.Symbol) bool {
    const p = attribute(c, macro, "allow_internal_unstable") orelse return false;
    const h = c.home(macro);
    const args = h.ast(p.buffer).as(.attr, p.node).args;
    const v = h.view(p.buffer);
    for (@backingInt(args.start)..@backingInt(args.end)) |i| {
        if (tt.ident(v.tokens.tags[i]) and v.tokens.text.at(i) == feature) return true;
    }
    return false;
}

pub fn attribute(c: *const Crate, d: Def, name: []const u8) ?defs.Place {
    const h = c.home(d);
    for (c.attrs(d)) |p| {
        const t = h.ast(p.buffer);
        if (t.tag(p.node) != .attr) continue;
        const path = t.list(t.as(.path, t.as(.attr, p.node).path).segments);
        if (path.len == 1 and std.mem.eql(u8, h.text(h.symbol(p, t.token(path[0]))), name)) return p;
    }
    return null;
}

test "rust.names the arguments of a call that are read once answer for each token as a look for that token does" {
    const t = std.testing;
    const names = @import("crate.zig");
    const fixture = struct {
        fn read(_: Allocator, _: []const u8) ![]const u8 {
            return
            \\#![no_core] #[rustc_builtin_macro] macro_rules! stringify {()=>{}}
            \\#[rustc_builtin_macro] macro_rules! concat {()=>{}}
            \\macro_rules! same { ($($x:tt)*) => { $($x)* } }
            \\macro_rules! twice { ($e:expr) => { { let y = ($e, same!($e)); y.own() } } }
            \\macro_rules! item { ($n:ident) => { fn $n(x: u8) { twice!(x.given()); same!(same!(x.$n())); } } }
            \\item!(f); same! { item!(g); fn h(x: u8) { twice!(1); concat!("a", stringify!(x + 1)); } }
            ;
        }
    };
    var arena: std.heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const symbols = try a.create(names.Symbols);
    try symbols.init(a);
    const c = try names.build(a, .{
        .symbols = symbols,
        .id = @fromBackingInt(0),
        .name = "demo",
        .file = "lib.rs",
        .read = fixture.read,
        .edition = .rust2024,
    });
    try t.expectEqual(0, c.faults().len);
    var arguments: Arguments = .init(a);
    var answers: [2]usize = @splat(0);
    for (c.sources(), 0..) |*source, b| {
        for (0..source.tokens.tags.len) |i| {
            const token: tree.Token = @fromBackingInt(@as(u32, @intCast(i)));
            const buffer: ids.Buffer = @fromBackingInt(@as(u32, @intCast(b)));
            const held = try arguments.hold(&c, buffer, token);
            try t.expectEqual(passed(&c, buffer, token), held);
            answers[@intFromBool(held)] += 1;
        }
    }
    // Both occur beyond the tokens of the file itself, which no call gave.
    try t.expect(answers[1] > 20);
    try t.expect(answers[0] > c.sources()[0].tokens.tags.len + 20);
}
