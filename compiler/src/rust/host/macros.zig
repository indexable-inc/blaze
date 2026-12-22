//! Expands the macro crates that a build script calls, before the older
//! compiler sees the script. That compiler loads some macro crates into its
//! own process, so it is never given one: each becomes a program of its own
//! (macro_program.rs) that runs confined like a script, and the text it
//! answers takes the place of the call.
//!
//! Only `name::macro!(..)` as an expression or a statement of the script's one
//! file is replaced. Every other mention of the crate is refused by name.
const std = @import("std");
const host = @import("mod.zig");
const names = @import("../names/crate.zig");
const stability = @import("../names/stability.zig");
const tt = @import("../names/tt.zig");
const defs = @import("../names/defs.zig");
const cfg = @import("../names/cfg.zig");
const ids = @import("../ids.zig");
const tree = @import("../syntax/tree.zig");
const Tokens = @import("../syntax/tokens.zig").Tokens;
const Unit = @import("../package/units.zig").Unit;
const b = @import("bridge.zig");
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
        m.* = .{ .name = c.text(row.name), .kind = found.kind, .location = locate(spot.file, spot.bytes, spot.offset, spot.offset, def_site) };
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

const Edit = struct { start: usize, end: usize, text: S };
/// A call of `name` in the crate that the script calls `crate`. The tokens
/// `open..mate` hold the input.
const Call = struct { crate: S, name: S, start: usize, end: usize, open: u32 };

pub const Script = struct {
    text: S,
    root: S,
    view: tt.View,
    calls: []const Call,
    /// Imports that only rename a macro crate.
    blanks: []const Edit,

    /// `externs` are the names of the macro crates.
    pub fn parse(a: A, root: S, text: S, edition: ids.Edition, externs: []const S) !Script {
        const symbols = try a.create(tt.Symbols);
        try symbols.init(a);
        const v = try tt.lex(a, symbols, text, edition);
        const starts = v.tokens.starts orelse return error.MissingTokenPositions;
        const parsed = try @import("../syntax/parse.zig").parseFull(a, &v.tokens);
        const t = &parsed.tree;
        if (t.errors.items.len != 0) return error.InvalidScriptSyntax;
        var crates: std.StringArrayHashMapUnmanaged(S) = .empty;
        for (externs) |name| try crates.put(a, name, name);
        // The tokens where such a name means its macro crate for certain.
        var judged: std.ArrayList(u32) = .empty;
        var blanks: std.ArrayList(Edit) = .empty;
        for (t.list(t.as(.root, parsed.node).items)) |n| if (t.tag(n) == .item_use) {
            const item = t.as(.item_use, n);
            const use = t.as(.use_tree, item.tree);
            const rename = @backingInt(use.rename.unwrap() orelse continue);
            if (use.kind != .simple or item.attrs.len != 0 or item.vis.unwrap() != null) continue;
            const path = t.as(.path, use.prefix.unwrap() orelse continue);
            if (path.segments.len != 1) continue;
            const from = @backingInt(t.token(t.list(path.segments)[0]));
            const first = @backingInt(t.token(n));
            const target = for (externs) |name| {
                if (std.mem.eql(u8, name, v.word(from))) break name;
            } else continue;
            if (v.tokens.tags[first] != .kw_use or v.tokens.tags[rename + 1] != .semi or !tt.ident(v.tokens.tags[rename])) continue;
            const old = try crates.getOrPut(a, v.word(rename));
            if (old.found_existing) return error.UnsupportedMacroUse;
            old.value_ptr.* = target;
            try judged.appendSlice(a, &.{ from, rename });
            const start = starts[first];
            const end = starts[rename + 1] + 1;
            const blank = try a.dupe(u8, text[start..end]);
            for (blank) |*ch| if (ch.* != '\n') {
                ch.* = ' ';
            };
            try blanks.append(a, .{ .start = start, .end = end, .text = blank });
        };
        var calls: std.ArrayList(Call) = .empty;
        // A statement's macro is a node of its own beside the expression's.
        for ([_]bool{ true, false }) |statements| for (t.rows.items(.tag), 0..) |tag, i| {
            const n: tree.Index = @fromBackingInt(@as(u32, @intCast(i)));
            const path_node, const open, const whole = switch (tag) {
                .expr_macro => if (statements) continue else blk: {
                    const x = t.as(.expr_macro, n);
                    break :blk .{ x.path, @backingInt(x.open), true };
                },
                .stmt_macro => if (!statements) continue else blk: {
                    const x = t.as(.stmt_macro, n);
                    // `m! {}` can stand for several statements, and what follows
                    // it would continue an expression.
                    break :blk .{ x.path, @backingInt(x.open), x.attrs.len == 0 and v.tokens.tags[@backingInt(x.open)] != .l_brace };
                },
                else => continue,
            };
            const path = t.as(.path, path_node);
            if (path.global != .no or path.qself.unwrap() != null or path.segments.len != 2) continue;
            const segments = t.list(path.segments);
            const first = @backingInt(t.token(segments[0]));
            const crate = crates.get(v.word(first)) orelse continue;
            if (std.mem.findScalar(u32, judged.items, first) != null) continue;
            if (!whole) return error.UnsupportedMacroUse;
            try judged.append(a, first);
            try calls.append(a, .{ .crate = crate, .name = v.word(@backingInt(t.token(segments[1]))), .start = starts[first], .end = starts[v.mate[open]] + 1, .open = open });
        };
        // Macro input, attributes, other imports and a local item of that name
        // all leave a token that nothing above judged.
        for (v.tokens.tags, 0..) |tag, i| {
            if (!tt.ident(tag) or !crates.contains(v.word(@intCast(i)))) continue;
            if (std.mem.findScalar(u32, judged.items, @intCast(i)) == null) return error.UnsupportedMacroUse;
        }
        // A module sees no import of its parent, and another file can hold more.
        if (std.mem.findScalar(tree.Tag, t.rows.items(.tag), .item_mod) != null) return error.UnsupportedScriptModules;
        return .{ .text = text, .root = root, .view = v, .calls = calls.items, .blanks = blanks.items };
    }

    /// One batch holds every call of one crate, in the order of `calls`.
    pub fn requests(self: Script, a: A, crate: S, macros: []const Macro) ![]const host.batch.Request {
        var out: std.ArrayList(host.batch.Request) = .empty;
        const starts = self.view.tokens.starts.?;
        for (self.calls) |call| {
            if (!std.mem.eql(u8, call.crate, crate)) continue;
            const index = for (macros, 0..) |m, i| {
                if (m.kind == .bang and std.mem.eql(u8, m.name, call.name)) break i;
            } else return error.UnknownScriptMacro;
            const first = call.open + 1;
            const count = self.view.mate[call.open] - first;
            const spans = try a.alloc(host.expansion.InputSpan, count);
            var locations: std.ArrayList(host.server.Location) = .empty;
            try locations.append(a, macros[index].location);
            try locations.append(a, locate(self.root, self.text, call.start, call.end, call_site));
            var mixed = locations.items[1];
            mixed.source = mixed_site;
            try locations.append(a, mixed);
            for (locations.items, 1..) |*global, context| global.context = @intCast(context);
            for (spans, first..) |*span, i| {
                const word = starts[i] + try self.width(@intCast(i));
                const own: b.Span = @fromBackingInt(@as(u32, @intCast(locations.items.len + 1)));
                try locations.append(a, locate(self.root, self.text, starts[i], word, own));
                span.* = .{ .token = own };
                const mate = self.view.mate[i];
                if (mate <= i) continue;
                span.entire = @fromBackingInt(@as(u32, @intCast(locations.items.len + 1)));
                try locations.append(a, locate(self.root, self.text, starts[i], starts[mate] + 1, span.entire.?));
            }
            const input = try host.expansion.input(try a.alloc(u8, 64 + 128 * spans.len + 8 * (call.end - call.start)), self.view, first, spans);
            try out.append(a, .{ .index = @intCast(index), .globals = .{ def_site, call_site, mixed_site }, .spans = locations.items, .input = input });
        }
        return out.items;
    }

    fn width(self: Script, i: u32) !usize {
        const raw = self.view.tokens.tags[i] == .raw_ident;
        const n = self.view.word(i).len + @as(usize, if (raw) 2 else 0);
        const at = self.view.tokens.starts.?[i];
        if (!std.mem.endsWith(u8, self.text[at..][0..n], self.view.word(i))) return error.UnsupportedMacroInputToken;
        return n;
    }

    /// `answers` follow `calls`.
    pub fn replaced(self: Script, a: A, answers: []const S) !S {
        const edits = try std.mem.concat(a, Edit, &.{ self.blanks, try a.alloc(Edit, answers.len) });
        for (edits[self.blanks.len..], self.calls, answers) |*edit, call, text| edit.* = .{ .start = call.start, .end = call.end, .text = text };
        std.mem.sort(Edit, edits, {}, struct {
            fn less(_: void, x: Edit, y: Edit) bool {
                return x.start < y.start;
            }
        }.less);
        var out: std.ArrayList(u8) = .empty;
        var at: usize = 0;
        for (edits) |edit| {
            if (edit.start < at) return error.OverlappingMacroCalls;
            try out.appendSlice(a, self.text[at..edit.start]);
            try out.appendSlice(a, edit.text);
            at = edit.end;
        }
        try out.appendSlice(a, self.text[at..]);
        return out.items;
    }
};

const def_site: b.Span = @fromBackingInt(1);
const call_site: b.Span = @fromBackingInt(2);
const mixed_site: b.Span = @fromBackingInt(3);

fn locate(file: S, text: S, start: usize, end: usize, own: b.Span) host.server.Location {
    const line = if (std.mem.findScalarLast(u8, text[0..start], '\n')) |at| at + 1 else 0;
    var column: u64 = 1;
    for (text[line..start]) |ch| column += @intFromBool(ch & 0xc0 != 0x80);
    return .{ .context = 0, .file = file, .local = file, .start = start, .end = end, .line = 1 + std.mem.countScalar(u8, text[0..start], '\n'), .column = column, .parent = null, .source = own, .text = if (start == end) null else text[start..end] };
}

/// The expansion as text that means the same where the call stood.
pub fn spelled(a: A, answer: host.batch.Expansion, spans: usize, edition: ids.Edition) !S {
    const symbols = try a.create(tt.Symbols);
    try symbols.init(a);
    const sent = try a.alloc(Tokens.Origin, spans);
    // The token of an origin is the number of the span whose hygiene it has.
    for (sent, 1..) |*origin, i| origin.* = .{ .context = .root, .edition = edition, .span = .{ .buffer = @fromBackingInt(0), .token = @intCast(i) } };
    const origins = try std.mem.concat(a, Tokens.Origin, &.{ sent, try a.alloc(Tokens.Origin, answer.derived.len) });
    for (origins[spans..], answer.derived) |*origin, d| origin.* = sent[@backingInt(d.context) - 1];
    const tokens = try host.expansion.tokens(a, symbols, answer.frame, origins, origins[0]);
    const v = try tt.index(a, symbols, tokens, @fromBackingInt(0));
    var out: std.ArrayList(u8) = .empty;
    // An expansion is one operand, whatever operators it holds.
    try out.append(a, '(');
    for (tokens.tags[0 .. tokens.tags.len - 1], 0..) |tag, i| {
        if (tag == .open_none or tag == .close_none) return error.UnsupportedInvisibleGroup;
        const span = tokens.origin.?[i].span.token;
        // Text keeps no hygiene: such a name could meet one of the script.
        if (tt.ident(tag) and (span == @backingInt(def_site) or span == @backingInt(mixed_site))) return error.UnsupportedMacroHygiene;
        if (i != 0) try out.append(a, ' ');
        if (tag == .raw_ident) try out.appendSlice(a, "r#");
        const word = v.word(@intCast(i));
        if (word.len == 0) return error.UnsupportedMacroOutputToken;
        try out.appendSlice(a, word);
    }
    try out.append(a, ')');
    return out.items;
}

test "rust.host script macro calls become text and other uses are refused" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    for ([_]struct { S, anyerror!S }{
        .{ "fn main() { if m::cfg!(a(1.2)) {} }", "fn main() { if <cfg> {} }" },
        .{ "use m as n;\nfn main() { let x = !n::cfg![(é, 'b', r#fn)] && y; }", "           \nfn main() { let x = !<cfg> && y; }" },
        .{ "fn main() { m::cfg!(); m::cfg!() }", "fn main() { <cfg>; <cfg> }" },
        .{ "fn main() { print!(\"m::cfg!()\"); } // m", "fn main() { print!(\"m::cfg!()\"); } // m" },
        .{ "fn main() { m::cfg! {} (x) }", error.UnsupportedMacroUse },
        .{ "fn main() { print!(\"{}\", m::cfg!()); }", error.UnsupportedMacroUse },
        .{ "fn main() { match 1 { m::cfg!() => {} } }", error.UnsupportedMacroUse },
        .{ "fn main() { let x: m::cfg!() = 1; }", error.UnsupportedMacroUse },
        .{ "use m::cfg; fn main() { cfg!(); }", error.UnsupportedMacroUse },
        .{ "pub use m as n; fn main() { n::cfg!(); }", error.UnsupportedMacroUse },
        .{ "#[cfg(x)] use m as n; fn main() { n::cfg!(); }", error.UnsupportedMacroUse },
        .{ "#[m::cfg] fn main() {}", error.UnsupportedMacroUse },
        .{ "m::cfg!(); fn main() {}", error.UnsupportedMacroUse },
        .{ "fn main() { let m = 1; m::cfg!(); }", error.UnsupportedMacroUse },
        .{ "fn main() { m::cfg!(m::cfg!()); }", error.UnsupportedMacroUse },
        .{ "mod other; fn main() { m::cfg!(); }", error.UnsupportedScriptModules },
        .{ "fn main( {}", error.UnclosedDelimiter },
        .{ "fn main() { let = ; }", error.InvalidScriptSyntax },
    }) |case| {
        errdefer std.debug.print("{s}\n", .{case[0]});
        const script = Script.parse(a, "/build.rs", case[0], .rust2021, &.{"m"});
        const want = case[1] catch |err| {
            try t.expectError(err, script);
            continue;
        };
        const s = try script;
        const answers = try a.alloc(S, s.calls.len);
        for (answers, s.calls) |*answer, call| answer.* = try std.mem.concat(a, u8, &.{ "<", call.name, ">" });
        try t.expectEqualStrings(want, try s.replaced(a, answers));
        const macros = [_]Macro{.{ .name = "cfg", .kind = .bang, .location = locate("/m.rs", "", 0, 0, def_site) }};
        for (try s.requests(a, "m", &macros)) |r| for (r.spans[1..], 2..) |span, i| {
            try t.expectEqualStrings(span.text.?, case[0][span.start..span.end]);
            try t.expectEqual(i, @backingInt(span.source));
        };
        if (s.calls.len != 0) {
            try t.expectError(error.UnknownScriptMacro, s.requests(a, "m", &.{}));
            try t.expectError(error.UnknownScriptMacro, s.requests(a, "m", &.{.{ .name = "cfg", .kind = .derive, .location = macros[0].location }}));
        }
    }
    const located = locate("f", "a\né b", 5, 6, call_site);
    try t.expectEqualDeep([_]u64{ 2, 3 }, [_]u64{ located.line, located.column });
    var bytes: [256]u8 = undefined;
    for ([_]struct { b.Span, anyerror!S }{ .{ call_site, "(r#fn - 1)" }, .{ mixed_site, error.UnsupportedMacroHygiene }, .{ def_site, error.UnsupportedMacroHygiene } }) |case| {
        const frame = try b.encode(&bytes, &.{
            .{ .ident = .{ .symbol = "fn", .prefix = .raw, .span = case[0] } },
            .{ .punct = .{ .ch = '-', .joint = false, .span = def_site } },
            .{ .literal = .{ .kind = .integer, .symbol = "1", .suffix = null, .span = call_site } },
        });
        const answer = host.batch.Expansion{ .frame = frame, .derived = &.{}, .diagnostics = &.{} };
        if (case[1]) |want| try t.expectEqualStrings(want, try spelled(a, answer, 3, .rust2021)) else |err| try t.expectError(err, spelled(a, answer, 3, .rust2021));
    }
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

test "rust.host confined macro program expands the calls of a script" {
    const t = std.testing;
    if (@import("builtin").os.tag != .macos) return error.SkipZigTest;
    const root = t.environ.getPosix("BLAZE_HOST_FIXTURE") orelse return error.SkipZigTest;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const at = struct {
        fn at(m: A, dir: S, name: S) !S {
            return std.fs.path.join(m, &.{ dir, name });
        }
    }.at;
    const library = try at(a, root, "macros.dylib");
    var runner = host.Runner{ .io = t.io, .worker = try at(a, root, "worker"), .program = .{ .library = library } };
    const here = locate("/m.rs", "", 0, 0, def_site);
    // The names and their order are those of verify.sh.
    const macros = [_]Macro{ .{ .name = "same", .kind = .bang, .location = here }, .{ .name = "opens", .kind = .bang, .location = here } };
    // `opens` answers whether it could read the library's directory or keep its path.
    const script = try Script.parse(a, "/build.rs", "fn main() { if m::same!(1 == [r#fn, 'a'][0]) { m::opens!() } }", .rust2021, &.{"m"});
    const requests = try script.requests(a, "m", &macros);
    const src = try at(a, root, "src");
    const out = try at(a, root, "macro_out");
    try std.Io.Dir.cwd().createDir(t.io, out, .default_dir);
    const packet = try host.batch.encode(a, requests, src, null, &.{}, &.{});
    const ran = runner.expand(a, try at(a, root, "macro_program"), src, out, &.{.{ .name = "BLAZE_MACRO_HOST", .value = library }}, packet) catch |err| {
        std.debug.print("{s}\n", .{runner.diagnostic});
        return err;
    };
    const answers = try a.alloc(S, requests.len);
    for (answers, try host.batch.answers(a, ran.stdout, requests), requests) |*text, answer, r| text.* = try spelled(a, answer.expanded, r.spans.len, .rust2021);
    try t.expectEqualStrings("fn main() { if (1 == [ r#fn , 'a' ] [ 0 ]) { (false) } }", try script.replaced(a, answers));
}
