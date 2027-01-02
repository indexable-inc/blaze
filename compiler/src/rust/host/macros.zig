//! The program that runs the macros of one macro crate. The compiler never loads a macro crate: each
//! becomes a program of its own (macro_program.rs) that runs confined like a build script.
const std = @import("std");
const host = @import("mod.zig");
const names = @import("../names/crate.zig");
const stability = @import("../names/stability.zig");
const defs = @import("../names/defs.zig");
const ids = @import("../ids.zig");
const paths = @import("../paths.zig");
const Unit = @import("../package/units.zig").Unit;
const S = []const u8;
const A = std.mem.Allocator;
const Io = std.Io;
const mem = std.mem;

pub const program = @embedFile("macro_program.rs");

pub const Kind = enum { bang, attribute, derive };
/// `name` is the function. Only its order here numbers it in the program.
pub const Macro = struct { name: S, kind: Kind };

/// In the keys of stored programs and in the name of `ready`. Raise it when a crate gets another list or another text,
/// so that programs of both kinds lie side by side, and an older compiler keeps its own.
pub const version = "macro-program-v2";

/// In the keys of programs that are compiled with what macros gave. Raise it when the library could have given a wrong
/// answer. The library itself is in no such key: with each edit of it, every script that calls a macro would be lost.
pub const answers = "macro-answers-v1";

pub const Registered = struct { def: ids.Def, kind: Kind, blaze_file: bool };

/// In the order that numbers them in the program. Other crates' macros write some of them (synstructure's
/// `decl_derive!`, an attribute over the function), so `c` is complete only if it has no fault.
pub fn registered(a: A, c: *const names.Crate) ![]const Registered {
    var out: std.ArrayList(Registered) = .empty;
    for (c.rows.items(.kind), 0..) |kind, i| {
        const d = try ids.Def.init(c.options.id, @intCast(i));
        const row = c.row(d);
        if (kind != .fn_ or row.parent != c.table.root) continue;
        const found: Kind = for ([_]struct { S, Kind }{
            .{ "proc_macro", .bang },          .{ "proc_macro_attribute", .attribute },
            .{ "proc_macro_derive", .derive },
        }) |pair| {
            if (stability.attribute(c, d, pair[0]) != null) break pair[1];
        } else continue;
        const blaze_file = if (c.options.face_writers) |writers| blk: {
            if (out.items.len >= writers.len) return error.MismatchedMacroFace;
            break :blk writers[out.items.len];
        } else paths.isBlazeFile((try c.enclosingFile(row.place.buffer)).file);
        try out.append(a, .{ .def = d, .kind = found, .blaze_file = blaze_file });
    }
    if (c.options.face_writers) |writers| if (out.items.len != writers.len) return error.MismatchedMacroFace;
    return out.items;
}

/// Whether `registered` has all of them although `c` was built without its dependencies: no macro that is missing
/// writes items of its root. A function elsewhere is no macro.
pub fn complete(c: *const names.Crate) bool {
    for (c.faults()) |f| switch (f.code) {
        .unresolved_macro, .gap => if (inRoot(c, f.place)) return false,
        else => {},
    };
    return true;
}

/// Whether `place` is an item of the root module, or an attribute of one.
fn inRoot(c: *const names.Crate, place: defs.Place) bool {
    var at = place;
    while (true) {
        const t = c.ast(at.buffer);
        // The root of a tree is its first node.
        if (t.tag(.none) != .root) return false;
        for (t.list(t.as(.root, .none).items)) |item| {
            if (item == at.node) break;
            const attrs = switch (t.get(item)) {
                inline else => |x| if (@typeInfo(@TypeOf(x)) == .@"struct" and @hasField(@TypeOf(x), "attrs"))
                    x.attrs
                else
                    continue,
            };
            if (mem.indexOfScalar(@import("../syntax/tree.zig").Index, t.list(attrs), at.node) != null) break;
        } else return false;
        switch (c.sources()[@backingInt(at.buffer)].from) {
            .file => return @backingInt(at.buffer) == 0,
            .call => |call| at = call,
        }
    }
}

pub fn listed(a: A, c: *const names.Crate) ![]const Macro {
    return entries(a, c, try registered(a, c));
}

pub fn entries(a: A, c: *const names.Crate, list: []const Registered) ![]const Macro {
    const out = try a.alloc(Macro, list.len);
    for (out, list) |*m, found| m.* = .{ .name = c.text(c.column(found.def, .name)), .kind = found.kind };
    return out;
}

/// The declarations stand together in the target's root file, even when different files wrote them.
pub const Face = struct {
    source: S,
    blaze_files: []const bool,

    pub fn options(f: Face, base: names.Options) names.Options {
        var o = base;
        o.source = f.source;
        o.face_writers = f.blaze_files;
        return o;
    }
};

/// Only the macros cross to another system, in the order that numbers them in the host program.
pub fn face(a: A, c: *const names.Crate) !Face {
    var out = Io.Writer.Allocating.init(a);
    const w = &out.writer;
    const list = try registered(a, c);
    const writers = try a.alloc(bool, list.len);
    for (list, writers) |m, *writer| {
        writer.* = m.blaze_file;
        switch (c.metadata.items[m.def.index].procedural orelse return error.MacroWithoutAttribute) {
            .function => try w.writeAll("#[proc_macro]"),
            .attribute => try w.writeAll("#[proc_macro_attribute]"),
            .derive => |d| {
                try w.print("#[proc_macro_derive({s}", .{c.text(d.name)});
                for (d.helpers, 0..) |helper, i| {
                    try w.print("{s}{s}", .{ if (i == 0) ", attributes(" else ", ", c.text(helper) });
                }
                try w.writeAll(if (d.helpers.len == 0) ")]" else "))]");
            },
        }
        try w.print(" pub fn r#{s}() {{}}\n", .{c.text(c.column(m.def, .name))});
    }
    return .{ .source = out.written(), .blaze_files = writers };
}

/// The root file of the program, for a crate linked as `macros`.
pub fn source(a: A, list: []const Macro) !S {
    var out = Io.Writer.Allocating.init(a);
    try out.writer.print("{s}\nstatic ENTRIES: [Entry; {d}] = [\n", .{ program, list.len });
    for (list) |m| {
        if (mem.eql(u8, m.name, "macros")) return error.UnsupportedMacroName;
        try out.writer.print("    Entry {{ client: Client::expand{s}(macros::r#{s}), attribute: {d} }},\n", .{
            if (m.kind == .attribute) "2" else "1", m.name,
            @intFromBool(m.kind == .attribute),
        });
    }
    try out.writer.writeAll("];\n");
    return out.written();
}

/// The program that runs the macros of `units[index]`, as the unit after the last one it links. It exports nothing
/// and `dir` holds only its source, which this writes. The caller plans up to that unit.
pub fn programUnits(a: A, io: Io, units: []const Unit, index: usize, list: []const Macro, dir: S) ![]const Unit {
    const crate = units[index];
    if (crate.target.kind != .proc_macro) return error.ExpectedMacroCrate;
    const root = try std.fs.path.join(a, &.{ dir, "main.rs" });
    try Io.Dir.cwd().writeFile(io, .{ .sub_path = root, .data = try source(a, list) });
    var flags: std.ArrayList(S) = .empty;
    for (crate.cfgs) |flag| {
        if (!mem.eql(u8, flag, "proc_macro") and !mem.startsWith(u8, flag, "feature=")) try flags.append(a, flag);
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
        .dependencies = try a.dupe(
            std.meta.Elem(@FieldType(Unit, "dependencies")),
            &.{.{ .extern_name = "macros", .unit = index }},
        ),
        .build_script = null,
        .host = true,
        .harness = false,
        .triple = crate.triple,
    };
    return out;
}

test "rust.host macro crates list the functions their flags leave and other crates' macros write" {
    const t = std.testing;
    const fixture = struct {
        fn read(_: A, file: S) !S {
            if (mem.eql(u8, file, "lib")) {
                return "#![no_std] #[macro_export] macro_rules! made { ($n:ident) => { #[proc_macro_attribute] pub fn $n(_: u8, i: u8) -> u8 { i } } }";
            }
            return "#![no_std] extern crate lib;\n#[cfg(not(old))] #[proc_macro] pub fn cfg(i: u8) -> u8 { i }\n#[cfg(old)] #[proc_macro] pub fn gone(i: u8) -> u8 { i }\nlib::made!(at); fn plain() {}";
        }
    };
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const symbols = try a.create(names.Symbols);
    try symbols.init(a);
    const lib = try names.build(a, .{
        .symbols = symbols,
        .id = @fromBackingInt(0),
        .name = "lib",
        .file = "lib",
        .read = fixture.read,
        .edition = .rust2021,
    });
    const c = try names.build(a, .{
        .symbols = symbols,
        .id = @fromBackingInt(1),
        .name = "m",
        .file = "m",
        .read = fixture.read,
        .edition = .rust2021,
        .libraries = &.{&lib},
    });
    try t.expect(complete(&c));
    inline for (.{
        .{ "lib::made!(at);", false },
        .{ "macro_rules! mine { () => { lib::made!(at); } } mine!();", false },
        .{ "#[lib::over] #[proc_macro] pub fn at(i: u8) -> u8 { i }", false },
        .{
            "#[proc_macro] pub fn at(i: u8) -> u8 { lib::quote!(i) } mod kw { lib::made!(at); #[derive(lib::D)] struct S; }",
            true,
        },
        .{ "#[derive(lib::D)] struct S;", false },
    }) |case| {
        const alone = try names.build(a, .{
            .symbols = symbols,
            .id = @fromBackingInt(1),
            .name = "m",
            .file = "m",
            .source = "#![no_std] " ++ case[0],
            .read = fixture.read,
            .edition = .rust2021,
        });
        errdefer for (alone.faults()) |f| std.debug.print("{s}: {t} {s}\n", .{ case[0], f.code, f.text });
        try t.expectEqual(case[1], complete(&alone));
    }
    const list = try listed(a, &c);
    try t.expectEqual(2, list.len);
    const text = try source(a, list);
    // Not the same any more? Then raise `version`: every stored program is out of date.
    try t.expectEqualStrings(
        \\
        \\static ENTRIES: [Entry; 2] = [
        \\    Entry { client: Client::expand1(macros::r#cfg), attribute: 0 },
        \\    Entry { client: Client::expand2(macros::r#at), attribute: 1 },
        \\];
        \\
    , text[program.len..]);
}

test "rust.host the face of a macro crate has the same macros in the same order" {
    const t = std.testing;
    const whole =
        "#![no_core] #[proc_macro_derive(Give, attributes(give, r#type))] pub fn give(i: u8) -> u8 { i } mod m { pub struct Give; }\n#[cfg(any())] #[proc_macro] pub fn gone(i: u8) -> u8 { i }\n#[proc_macro_attribute] pub fn at(_: u8, i: u8) -> u8 { i } #[proc_macro_derive(Bare)] pub fn bare(i: u8) -> u8 { i } #[proc_macro] pub fn r#match(i: u8) -> u8 { i }";
    const fixture = struct {
        fn read(_: A, _: S) !S {
            return whole;
        }
    };
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const symbols = try a.create(names.Symbols);
    try symbols.init(a);
    const c = try names.build(a, .{
        .symbols = symbols,
        .id = @fromBackingInt(0),
        .name = "m",
        .file = "m",
        .read = fixture.read,
        .edition = .rust2021,
    });
    const declarations = try face(a, &c);
    const f = try names.build(a, declarations.options(.{
        .symbols = symbols,
        .id = @fromBackingInt(1),
        .name = "m",
        .file = "m",
        .read = fixture.read,
        .edition = .rust2021,
    }));
    try t.expectEqual(0, f.faults().len);
    try t.expectEqual(4, (try listed(a, &c)).len);
    try t.expectEqualDeep(try listed(a, &c), try listed(a, &f));
    try t.expectEqualDeep(declarations, try face(a, &f));
}
