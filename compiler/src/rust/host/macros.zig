//! The program that runs the macros of one macro crate. The compiler never loads a macro crate: each
//! becomes a program of its own (macro_program.rs) that runs confined like a build script.
const std = @import("std");
const host = @import("mod.zig");
const names = @import("../names/crate.zig");
const stability = @import("../names/stability.zig");
const defs = @import("../names/defs.zig");
const cfg = @import("../names/cfg.zig");
const ids = @import("../ids.zig");
const Unit = @import("../package/units.zig").Unit;
const S = []const u8;
const A = std.mem.Allocator;

pub const program = @embedFile("macro_program.rs");

pub const Kind = enum { bang, attribute, derive };
/// `name` is the function. Only its order here numbers it in the program.
pub const Macro = struct { name: S, kind: Kind, location: host.server.Location };

threadlocal var reading: std.Io = undefined;
fn read(a: A, path: S) anyerror!S {
    return std.Io.Dir.cwd().readFileAlloc(reading, path, a, .limited(16 << 20));
}

/// The macros a crate defines. They stand in its root module, so nothing that
/// an unresolved import leaves out can hide one.
pub fn defined(a: A, io: std.Io, unit: Unit) ![]const Macro {
    reading = io;
    var flags: std.ArrayList(S) = .empty;
    var values: std.ArrayList(cfg.Value) = .empty;
    for (unit.cfgs) |flag| {
        if (std.mem.findScalar(u8, flag, '=')) |eq| {
            try values.append(a, .{ .key = flag[0..eq], .value = std.mem.trim(u8, flag[eq + 1 ..], "\"") });
        } else try flags.append(a, flag);
    }
    const symbols = try a.create(names.Symbols);
    try symbols.init(a);
    const c = try a.create(names.Crate);
    c.* = try names.build(a, .{ .symbols = symbols, .id = @fromBackingInt(0), .name = unit.crate_name, .file = unit.root, .read = read, .edition = unit.edition, .cfg = .{ .flags = flags.items, .values = values.items, .features = unit.features } });
    const list = try registered(a, c);
    const out = try a.alloc(Macro, list.len);
    for (out, list) |*m, found| {
        const row = c.row(found.def);
        const spot = try c.find(row.place, null) orelse return error.MacroWithoutPlace;
        m.* = .{ .name = c.text(row.name), .kind = found.kind, .location = start(spot.file, spot.bytes, spot.offset) };
    }
    return out;
}

/// Whether the crate alone says what `buffer` holds. The older compiler and
/// `defined` see nothing that a macro of a dependency writes.
fn selfMade(c: *const names.Crate, buffer: ids.Buffer) bool {
    var at = buffer;
    while (true) switch (c.sources()[@backingInt(at)].from) {
        .file => return true,
        .call => |call| {
            const t = c.ast(call.buffer);
            if (t.tag(call.node) != .item_macro_call) return false;
            const by = c.path(.{ .buffer = call.buffer, .node = t.as(.item_macro_call, call.node).path }) orelse return false;
            if (by.res != .def or by.res.def.owner() != c.options.id) return false;
            at = call.buffer;
        },
    };
}

/// Raise it when `source` writes another program for the same crate.
pub const version = "macro-program-v1";

pub const Registered = struct { def: ids.Def, kind: Kind };

/// In the order that numbers them in the program, however much of the crate resolved.
pub fn registered(a: A, c: *const names.Crate) ![]const Registered {
    var out: std.ArrayList(Registered) = .empty;
    for (c.rows.items(.kind), 0..) |kind, i| {
        const d = try ids.Def.init(c.options.id, @intCast(i));
        const row = c.row(d);
        if (kind != .fn_ or row.parent != c.table.root) continue;
        const found: Kind = for ([_]struct { S, Kind }{ .{ "proc_macro", .bang }, .{ "proc_macro_attribute", .attribute }, .{ "proc_macro_derive", .derive } }) |pair| {
            if (stability.attribute(c, d, pair[0]) != null) break pair[1];
        } else continue;
        if (!selfMade(c, row.place.buffer)) return error.GeneratedMacroDefinition;
        try out.append(a, .{ .def = d, .kind = found });
    }
    return out.items;
}

/// The root file of the program, for a crate linked as `macros`.
pub fn source(a: A, list: []const Macro) !S {
    var out = std.Io.Writer.Allocating.init(a);
    try out.writer.print("{s}\nstatic ENTRIES: [Entry; {d}] = [\n", .{ program, list.len });
    for (list) |m| {
        if (std.mem.eql(u8, m.name, "macros")) return error.UnsupportedMacroName;
        try out.writer.print("    Entry {{ client: Client::expand{s}(macros::r#{s}), attribute: {d} }},\n", .{ if (m.kind == .attribute) "2" else "1", m.name, @intFromBool(m.kind == .attribute) });
    }
    try out.writer.writeAll("];\n");
    return out.written();
}

/// The program that runs the macros of `units[index]`, as the unit after the last one it links. It exports nothing
/// and `dir` holds only its source, which this writes. The caller plans up to that unit.
pub fn programUnits(a: A, io: std.Io, units: []const Unit, index: usize, list: []const Macro, dir: S) ![]const Unit {
    const crate = units[index];
    if (crate.target.kind != .proc_macro) return error.ExpectedMacroCrate;
    const root = try std.fs.path.join(a, &.{ dir, "main.rs" });
    try std.Io.Dir.cwd().writeFile(io, .{ .sub_path = root, .data = try source(a, list) });
    var flags: std.ArrayList(S) = .empty;
    for (crate.cfgs) |flag| {
        if (!std.mem.eql(u8, flag, "proc_macro") and !std.mem.startsWith(u8, flag, "feature=")) try flags.append(a, flag);
    }
    const out = try a.alloc(Unit, index + 2);
    @memcpy(out[0 .. index + 1], units[0 .. index + 1]);
    out[index + 1] = .{
        .package = .{ .name = "macro-program", .version = "0.0.0", .dir = dir },
        .target = .{ .kind = .bin, .name = "macro-program", .path = "main.rs" },
        .crate_name = "macro_program",
        .root = root,
        .edition = .rust2024,
        .features = &.{},
        .cfgs = flags.items,
        .env = &.{},
        .run_env = &.{},
        .dependencies = try a.dupe(std.meta.Elem(@FieldType(Unit, "dependencies")), &.{.{ .extern_name = "macros", .unit = index }}),
        .build_script = null,
        .host = true,
        .harness = false,
    };
    return out;
}

/// An empty place at byte `at`, for `Span::def_site()`.
fn start(file: S, text: S, at: usize) host.server.Location {
    const line = if (std.mem.findScalarLast(u8, text[0..at], '\n')) |end| end + 1 else 0;
    var column: u64 = 1;
    for (text[line..at]) |ch| column += @intFromBool(ch & 0xc0 != 0x80);
    return .{ .context = 0, .file = file, .local = file, .start = at, .end = at, .line = 1 + std.mem.countScalar(u8, text[0..at], '\n'), .column = column, .parent = null, .source = @fromBackingInt(1), .text = null };
}

test "rust.host macro crates list the functions their flags leave" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.writeFile(t.io, .{ .sub_path = "lib.rs", .data = "extern crate proc_macro; use proc_macro::TokenStream;\n#[cfg(not(old))] #[proc_macro] pub fn cfg(i: TokenStream) -> TokenStream { i }\n#[cfg(old)] #[proc_macro] pub fn gone(i: TokenStream) -> TokenStream { i }\nmacro_rules! made { ($n:ident) => { #[proc_macro_attribute] pub fn $n(_: TokenStream, i: TokenStream) -> TokenStream { i } } }\nmade!(at); fn plain() {}" });
    const root = try tmp.dir.realPathFileAlloc(t.io, "lib.rs", a);
    const unit = Unit{ .package = .{ .dir = std.fs.path.dirname(root).?, .name = "m", .version = "1.0.0" }, .target = .{ .kind = .proc_macro, .name = "m", .path = "lib.rs" }, .root = root, .crate_name = "m", .edition = .rust2018, .features = &.{}, .cfgs = &.{"proc_macro"}, .env = &.{}, .run_env = &.{}, .dependencies = &.{}, .build_script = null, .host = true, .harness = false };
    const list = try defined(a, t.io, unit);
    try t.expectEqual(2, list.len);
    try t.expectEqualStrings("cfg", list[0].name);
    try t.expectEqual(2, list[0].location.line);
    const text = try source(a, list);
    for ([_]S{ "[Entry; 2]", "Client::expand1(macros::r#cfg), attribute: 0", "Client::expand2(macros::r#at), attribute: 1" }) |part| try t.expect(std.mem.find(u8, text, part) != null);
}
