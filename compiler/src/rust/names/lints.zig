//! Whether one of rustc's lints speaks of a piece of code. In our language what they name is wrong. In Rust it is wrong
//! too, but the code can allow it, and no lint speaks of a package that somebody else maintains.
//!
//! What rustc refuses and this accepts:
//! - the lint in a crate that only warns of it and denies `warnings`
//! - an attribute that allows a lint inside of a `forbid` where nothing is wrong
//! - a number or a type with two layouts whose only leave is the attribute of a parameter, also a type parameter, and
//!   that stands in an item inside of it
//! - a type with two layouts whose only leave is the attribute of a type parameter
//! - a float that its type cannot hold
//!
//! Either can refuse what the other accepts in what a const parameter defaults to: here the attribute of the parameter
//! counts before that of its item, and rustc hears the parameter's only where the item has none.
const std = @import("std");
const ids = @import("../ids.zig");
const model = @import("../package/model.zig");
const Ruling = model.Ruling;
const names = @import("crate.zig");
const Crate = names.Crate;
const Place = @import("defs.zig").Place;
const Symbols = @import("../symbols.zig").Symbols;
const testing = std.testing;
const mem = std.mem;

/// What the attributes say of it, each inside of those before it. Null when none names it or its group.
pub fn said(lint: model.Lint, c: *const Crate, attrs: []const Place) ?Ruling {
    var out: ?Ruling = null;
    for (attrs) |p| {
        const word = @import("attrs.zig").wordAt(c, p) orelse continue;
        const level = std.meta.stringToEnum(model.Level, c.text(word)) orelse continue;
        const args = c.ast(p.buffer).as(.attr, p.node).args;
        if (@import("shapes.zig").namesLint(c.view(p.buffer), @backingInt(args.start), @backingInt(args.end), lint)) {
            out = Ruling.within(level.ruling(), out);
        }
    }
    return out;
}

/// What the attributes around a node in a body say of lints.
pub const Heard = struct {
    const all = std.enums.values(model.Lint);
    const Set = std.EnumSet(model.Lint);

    places: [all.len]Place = undefined,
    effective: [all.len]Set = undefined,
    count: u8 = 0,
    forbidden: Set = .empty,
    /// Of a number that its type cannot hold, where rustc hears it.
    numbers: ?Ruling = null,
    /// The block of the function or loop around the node, once its attributes are heard.
    body: ?Place = null,

    pub fn items(h: *const Heard) []const Place {
        return h.places[0..h.count];
    }

    pub fn hear(h: *Heard, c: *const Crate, attrs: []const Place) void {
        h.hearItems(c, attrs);
        h.hearNumbers(c, attrs);
    }

    /// Keep the attributes that still decide at least one lint, in source order.
    pub fn hearItems(h: *Heard, c: *const Crate, attrs: []const Place) void {
        for (attrs) |p| {
            var changed: Set = .empty;
            for (all) |lint| {
                if (h.forbidden.contains(lint)) continue;
                const ruling = said(lint, c, &.{p}) orelse continue;
                changed.insert(lint);
                if (ruling == .forbidden) h.forbidden.insert(lint);
            }
            if (changed.count() == 0) continue;
            var kept: u8 = 0;
            for (h.items(), h.effective[0..h.count]) |place, previous| {
                const remaining = previous.differenceWith(changed);
                if (remaining.count() == 0) continue;
                h.places[kept] = place;
                h.effective[kept] = remaining;
                kept += 1;
            }
            std.debug.assert(kept < all.len);
            h.places[kept] = p;
            h.effective[kept] = changed;
            h.count = kept + 1;
        }
    }

    pub fn hearNumbers(h: *Heard, c: *const Crate, attrs: []const Place) void {
        h.numbers = Ruling.within(said(.overflowing_literals, c, attrs), h.numbers);
    }
};

/// Whether the attributes of such a definition count for what is in it. The numbers in the bounds and the default of
/// a type parameter are constants of their own.
pub fn hears(lint: model.Lint, kind: @import("defs.zig").Kind) bool {
    return lint != .overflowing_literals or kind != .param_type;
}

/// Whether the node at `at` in `owner`, a definition of the crate `c`, may have what the lint names. `inner` is what
/// the attributes between it and the item around it say. `reader` gives the attributes of a definition: `c`, or a query
/// that notes who asked.
pub fn allowed(lint: model.Lint, c: *const Crate, reader: anytype, owner: ids.Def, at: Place, inner: ?Ruling) bool {
    const tokens = c.view(at.buffer).tokens;
    const token = @backingInt(c.ast(at.buffer).token(at.node));
    if (tokens.editionAt(token).isBlaze()) return false;
    const manifest = switch (c.options.lints) {
        .capped => return true,
        .ruled => |ruled| ruled.get(lint),
    };
    if (!lint.futureIncompatible() and foreign(c, owner, tokens.context(token))) return true;
    var ruling = inner;
    // A definition lies in one with a lower number, up to the root of the crate.
    var d = owner;
    while (d != ids.Def.none) {
        if (hears(lint, c.column(d, .kind))) ruling = Ruling.within(ruling, said(lint, c, reader.attrs(d)));
        const parent = c.column(d, .parent);
        std.debug.assert(parent == ids.Def.none or parent.index < d.index);
        d = parent;
    }
    return Ruling.within(ruling, manifest) == .allowed;
}

/// Whether the number at `at` in `owner` wraps where its type cannot hold it.
pub fn wraps(q: anytype, owner: ids.Def, at: Place) bool {
    const crate = q.fact(owner, .body);
    if (comptime !names.hasTokens(@TypeOf(crate.*))) return false;
    return allowed(.overflowing_literals, crate, q, owner, at, crate.numbers.get(at));
}

/// Whether a type may ask for two layouts at once.
pub fn mayMixLayouts(q: anytype, d: ids.Def) bool {
    const crate = q.fact(d, .shell);
    if (comptime !names.hasTokens(@TypeOf(crate.*))) return false;
    return allowed(.conflicting_repr_hints, crate, q, d, crate.column(d, .place), null);
}

/// Whether a macro of another crate than `owner`'s wrote it. Only that crate can change what the macro writes.
pub fn foreign(c: *const Crate, owner: ids.Def, written: ids.Context) bool {
    var context = written;
    // Each mark is older than the one that is written over it.
    while (context != .root) {
        const mark = c.contexts.items[@backingInt(context) - 1];
        if (mark.macro.crate != owner.crate) return true;
        std.debug.assert(@backingInt(mark.written) < @backingInt(context));
        context = mark.written;
    }
    return false;
}

const Fixture = struct {
    arena: std.heap.ArenaAllocator,
    symbols: Symbols,

    /// In place, because the symbols keep the address of the arena.
    fn init(f: *Fixture) !void {
        f.arena = .init(testing.allocator);
        errdefer f.arena.deinit();
        try f.symbols.init(f.arena.allocator());
    }

    fn deinit(f: *Fixture) void {
        f.symbols.deinit();
        f.arena.deinit();
    }

    fn read(_: mem.Allocator, source: []const u8) anyerror![]const u8 {
        return source;
    }

    /// `dep`, when given, is the crate before this one.
    fn crate(f: *Fixture, source: []const u8, edition: ids.Edition, lints: model.Lints, dep: ?*const Crate) !Crate {
        var options: names.Options = .{
            .symbols = &f.symbols,
            .id = @fromBackingInt(0),
            .name = "dep",
            .file = source,
            .read = read,
            .edition = edition,
            .lints = lints,
        };
        if (dep) |c| {
            options.id = @fromBackingInt(1);
            options.name = "user";
            options.deps = try f.arena.allocator().dupe(names.Dependency, &.{.{ .name = "dep", .crate = c }});
        }
        return names.build(f.arena.allocator(), options);
    }

    fn function(c: *const Crate) !ids.Def {
        for (0..c.count()) |i| {
            const d = try ids.Def.init(c.options.id, @intCast(i));
            if (c.column(d, .kind) == .fn_ and mem.eql(u8, c.text(c.column(d, .name)), "f")) return d;
        }
        return error.MissingFunction;
    }
};

test "rust.names the lint for `mut` before a parameter without a body is heard as rustc hears it" {
    const lint = "patterns_in_fns_without_body";
    const block = "macro_rules! m { () => { { trait T { fn f(mut self); } } } } ";
    const settings = [_]struct { model.Lints, ids.Edition }{
        .{ .unsaid, .rust2021 },
        .{ .capped, .rust2021 },
        .{ .capped, .blaze },
    };
    // How many are refused in Rust, in a package that somebody else maintains, and in our language.
    const cases = [_]struct { []const u8, [settings.len]u8 }{
        .{ "trait T { fn f(mut self, mut a: u8); }", .{ 2, 0, 2 } },
        .{ "#![allow(" ++ lint ++ ")] trait T { fn f(mut self); }", .{ 0, 0, 1 } },
        .{ "#![allow(future_incompatible)] trait T { fn f(mut self); }", .{ 0, 0, 1 } },
        .{ "#[deny(" ++ lint ++ ")] #[allow(" ++ lint ++ ")] trait T { fn f(mut self); }", .{ 0, 0, 1 } },
        .{ "#[allow(" ++ lint ++ ")] #[deny(" ++ lint ++ ")] trait T { fn f(mut self); }", .{ 1, 0, 1 } },
        // Nothing inside of a `forbid` takes it back.
        .{ "#![forbid(" ++ lint ++ ")] #[allow(" ++ lint ++ ")] trait T { fn f(mut self); }", .{ 1, 0, 1 } },
        .{
            "#![forbid(" ++
                lint ++
                ")] #[deny(" ++
                lint ++
                ")] mod m { #[allow(" ++
                lint ++
                ")] trait T { fn f(mut self); } }",
            .{ 1, 0, 1 },
        },
        .{ "#![forbid(future_incompatible)] #[allow(" ++ lint ++ ")] trait T { fn f(mut self); }", .{ 1, 0, 1 } },
        .{ "#![forbid(" ++ lint ++ ")] #[allow(future_incompatible)] trait T { fn f(mut self); }", .{ 1, 0, 1 } },
        .{
            "#[allow(" ++ lint ++ ")] mod m { #[forbid(" ++ lint ++ ")] mod n {} trait T { fn f(mut self); } }",
            .{ 0, 0, 1 },
        },
        .{
            "fn f() { #[forbid(" ++ lint ++ ")] { #[allow(" ++ lint ++ ")] { trait T { fn f(mut self); } } } }",
            .{ 1, 0, 1 },
        },
        .{ "#![allow(clippy::" ++ lint ++ ")] trait T { fn f(mut self); }", .{ 1, 0, 1 } },
        .{
            "#![feature(register_tool)] #![register_tool(future_incompatible)] " ++
                "#![allow(future_incompatible::custom)] trait T { fn f(mut self); }",
            .{ 1, 0, 1 },
        },
        .{ "#![allow(clippy::other, " ++ lint ++ ", reason = \"test\")] trait T { fn f(mut self); }", .{ 0, 0, 1 } },
        .{ "#![allow(unused)] trait T { fn f(mut self); }", .{ 1, 0, 1 } },
        .{ "#[allow(" ++ lint ++ ")] mod m { trait T { fn f(mut self); } }", .{ 0, 0, 1 } },
        .{ "#[warn(" ++ lint ++ ")] trait T { fn f(mut self); }", .{ 0, 0, 1 } },
        .{ "trait T { #[allow(" ++ lint ++ ")] fn f(mut self); fn g(mut self); }", .{ 1, 0, 2 } },
        .{ "#![allow(" ++ lint ++ ")] trait T { #[deny(" ++ lint ++ ")] fn f(mut self); }", .{ 1, 0, 1 } },
        .{ "fn f() { #[allow(" ++ lint ++ ")] { trait T { fn f(mut self); } } }", .{ 0, 0, 1 } },
        .{ "fn f() { #![allow(" ++ lint ++ ")] trait T { fn f(mut self); } }", .{ 0, 0, 1 } },
        .{ "fn f() { #[allow(" ++ lint ++ ")] let _x = { trait T { fn f(mut self); } 1 }; }", .{ 0, 0, 1 } },
        .{ "fn f() { #[allow(" ++ lint ++ ")] let _x = || { trait T { fn f(mut self); } 1 }; }", .{ 0, 0, 1 } },
        .{
            "fn f() { #[allow(" ++ lint ++ ")] { #[deny(" ++ lint ++ ")] { trait T { fn f(mut self); } } } }",
            .{ 1, 0, 1 },
        },
        .{
            "fn f() { #[deny(" ++ lint ++ ")] { #[allow(" ++ lint ++ ")] { trait T { fn f(mut self); } } } }",
            .{ 0, 0, 1 },
        },
        .{ "fn f() { #[allow(" ++ lint ++ ")] { 1 }; { trait T { fn f(mut self); } } }", .{ 1, 0, 1 } },
        .{ block ++ "fn f() { #[allow(" ++ lint ++ ")] let _x = m!(); }", .{ 0, 0, 1 } },
        .{ block ++ "fn f() { match 1 { #[allow(" ++ lint ++ ")] _ => m!() } }", .{ 0, 0, 1 } },
        .{ "struct S<#[allow(" ++ lint ++ ")] const N: usize = { trait T { fn f(mut self); } 1 }>;", .{ 0, 0, 1 } },
        .{
            "trait U<const N: usize> {} struct S<#[allow(" ++ lint ++ ")] T: U<{ trait T { fn f(mut self); } 1 }>>(T);",
            .{ 0, 0, 1 },
        },
        .{ "struct S<const N: usize = { trait T { fn f(mut self); } 1 }>;", .{ 1, 0, 1 } },
        .{ "fn f(_x: [u8; { trait T { fn f(mut self); } 1 }]) { #![allow(" ++ lint ++ ")] }", .{ 0, 0, 1 } },
        .{ "fn f(#[allow(" ++ lint ++ ")] _x: [u8; { trait T { fn f(mut self); } 1 }]) {}", .{ 0, 0, 1 } },
        .{
            "macro_rules! m { ($e:expr) => { #[allow(" ++
                lint ++
                ")] $e } } fn f() { m!({ trait T { fn f(mut self); } }); }",
            .{ 0, 0, 1 },
        },
        // Before an operator, a statement's attribute is of the first operand.
        .{ "fn f() { let _x; #[allow(" ++ lint ++ ")] _x = { trait T { fn f(mut self); } 1 }; }", .{ 1, 0, 1 } },
        .{
            "#![allow(" ++
                lint ++
                ")] fn f() { let _x; #[deny(" ++
                lint ++
                ")] _x = { trait T { fn f(mut self); } 1 }; }",
            .{ 0, 0, 1 },
        },
        .{ "fn f() { #[allow(" ++ lint ++ ")] ({ trait T { fn f(mut self); } 1 }) == 1; }", .{ 0, 0, 1 } },
        // rustc does not listen to a macro call or to the parameter.
        .{
            block ++ "macro_rules! n { ($e:expr) => { { #[allow(" ++ lint ++ ")] $e } } } fn f() { n!(m!()) }",
            .{ 1, 0, 1 },
        },
        .{ block ++ "fn f() { #[allow(" ++ lint ++ ")] m!(); }", .{ 1, 0, 1 } },
        .{ block ++ "fn f() { #[allow(" ++ lint ++ ")] m!{} }", .{ 1, 0, 1 } },
        .{ block ++ "fn f() { #[allow(" ++ lint ++ ")] m!() }", .{ 1, 0, 1 } },
        .{ block ++ "fn f() { #[allow(" ++ lint ++ ")] m!() == (); }", .{ 1, 0, 1 } },
        .{ "trait T { fn f(#[allow(" ++ lint ++ ")] mut a: u8); }", .{ 1, 0, 1 } },
        .{ "macro_rules! m { () => { trait T { fn f(mut self); } } } m!();", .{ 1, 0, 1 } },
        // The rest is no lint.
        .{ "trait T { fn f(ref a: u8); }", .{ 1, 1, 1 } },
        .{ "trait T { fn f(mut a @ _: u8); }", .{ 1, 1, 1 } },
        .{ "trait T { fn f((a, b): (u8, u8)); }", .{ 1, 1, 1 } },
        .{ "extern \"C\" { fn f(mut a: u8); }", .{ 1, 1, 1 } },
        .{ "struct S; impl S { fn f(mut self); }", .{ 1, 1, 1 } },
        .{ "type F = fn(mut a: u8);", .{ 1, 1, 1 } },
        .{ "trait T { fn f(g: fn(mut a: u8)); }", .{ 1, 1, 1 } },
    };
    for (cases) |case| {
        for (settings, case[1]) |setting, refused| {
            errdefer std.debug.print("{t} {t}: {s}\n", .{ setting[0], setting[1], case[0] });
            var fixture: Fixture = undefined;
            try fixture.init();
            defer fixture.deinit();
            const c = try fixture.crate(case[0], setting[1], setting[0], null);
            try testing.expectEqual(refused, c.faults().len);
            for (c.faults()) |f| try testing.expectEqual(.parameter_pattern, f.code);
        }
    }
}

test "rust.names an item of a block has the lints of what is around the block" {
    const lint = "#[allow(overflowing_literals)] ";
    const cases = [_]struct { []const u8, bool }{
        .{ "fn g() { fn f() {} }", false },
        .{ "fn g() { " ++ lint ++ "{ fn f() {} } }", true },
        .{ "fn g() { " ++ lint ++ "{ #[deny(overflowing_literals)] fn f() {} } }", false },
        .{ "fn g() { " ++ lint ++ "let _x = { fn f() {} }; }", true },
        .{ "fn g() { #[allow(overflowing_literals, future_incompatible)] #[deny(overflowing_literals)] " ++
            "{ trait T { fn m(mut self); } fn f() {} } }", false },
        .{ "fn g() { #[forbid(overflowing_literals)] #[allow(overflowing_literals, future_incompatible)] " ++
            "{ trait T { fn m(mut self); } fn f() {} } }", false },
        .{ "macro_rules! m { () => { { fn f() {} } } } fn g() { " ++ lint ++ "m!(); }", false },
    };
    for (cases) |case| {
        errdefer std.debug.print("{s}\n", .{case[0]});
        var fixture: Fixture = undefined;
        try fixture.init();
        defer fixture.deinit();
        const c = try fixture.crate(case[0], .rust2021, .unsaid, null);
        try testing.expectEqual(0, c.faults().len);
        const f = try Fixture.function(&c);
        try testing.expectEqual(case[1], allowed(.overflowing_literals, &c, &c, f, c.column(f, .place), null));
    }
}

test "rust.names the lint attributes of a statement do not retain every prefix or reach its sibling" {
    const lint = "#[allow(overflowing_literals)] ";
    const repeated: [1024][lint.len]u8 = @splat(lint.*);
    var fixture: Fixture = undefined;
    try fixture.init();
    defer fixture.deinit();
    const source = try mem.concat(
        fixture.arena.allocator(),
        u8,
        &.{ "fn g() { ", mem.sliceAsBytes(&repeated), "let _x = 1; { fn f() {} } }" },
    );
    const c = try fixture.crate(source, .rust2021, .unsaid, null);
    try testing.expectEqual(0, c.faults().len);
    const f = try Fixture.function(&c);
    try testing.expect(!allowed(.overflowing_literals, &c, &c, f, c.column(f, .place), null));
    try testing.expect(fixture.arena.queryCapacity() < 4 * 1024 * 1024);
}

test "rust.names sibling blocks with items share repeated lint attributes" {
    const lint = "#[allow(overflowing_literals)] ";
    const block = "{ fn f() {} } ";
    const attrs: [2048][lint.len]u8 = @splat(lint.*);
    const siblings: [1024][block.len]u8 = @splat(block.*);
    var fixture: Fixture = undefined;
    try fixture.init();
    defer fixture.deinit();
    const source = try mem.concat(fixture.arena.allocator(), u8, &.{
        "fn g() { ", mem.sliceAsBytes(&attrs), "{ ", mem.sliceAsBytes(&siblings), "} }",
    });
    const c = try fixture.crate(source, .rust2021, .unsaid, null);
    try testing.expectEqual(0, c.faults().len);
    const f = try Fixture.function(&c);
    try testing.expect(allowed(.overflowing_literals, &c, &c, f, c.column(f, .place), null));
    try testing.expect(fixture.arena.queryCapacity() < attrs.len * siblings.len * @sizeOf(Place));
}

test "rust.names the attributes in the body of a function and on a parameter are read once" {
    const cases = [_]struct { []const u8, usize }{
        .{ "fn f(#[cfg_attr(all(), 1)] _x: u8) {}", 1 },
        .{ "fn f() { let _ = |#[cfg_attr(all(), 1)] _x: u8| {}; }", 1 },
        .{ "fn f() { #![cfg_attr(all(), 1)] }", 1 },
        .{ "fn f() { #![cfg(any())] }", 0 },
    };
    for (cases) |case| {
        errdefer std.debug.print("{s}\n", .{case[0]});
        var fixture: Fixture = undefined;
        try fixture.init();
        defer fixture.deinit();
        const c = try fixture.crate(case[0], .rust2021, .unsaid, null);
        try testing.expectEqual(case[1], c.faults().len);
        const f = try Fixture.function(&c);
        const place = c.column(f, .place);
        const body = c.ast(place.buffer).as(.item_fn, place.node).body;
        try testing.expect(c.active(place));
        try testing.expectEqual(case[1] != 0, !c.inactive.contains(.{ .buffer = place.buffer, .node = body }));
    }
}

test "rust.names the lint for `mut` speaks of what another crate's macro writes" {
    var fixture: Fixture = undefined;
    try fixture.init();
    defer fixture.deinit();
    const dep = try fixture.crate(
        "#[macro_export] macro_rules! make { () => { trait T { fn f(mut self); } } }",
        .rust2021,
        .capped,
        null,
    );
    const user = try fixture.crate("dep::make!();", .rust2021, .unsaid, &dep);
    try testing.expectEqual(0, dep.faults().len);
    try testing.expectEqual(1, user.faults().len);
    try testing.expectEqual(.parameter_pattern, user.faults()[0].code);
}
