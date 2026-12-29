//! Resolve the holes once. A capture-free closure identifies the template at monomorphization.
const std = @import("std");
const ids = @import("../ids.zig");
const tt = @import("tt.zig");
const Crate = @import("crate.zig").Crate;
const Place = @import("defs.zig").Place;
const Str = []const u8;
const A = std.mem.Allocator;
const Near = @import("../../store/near.zig").Near;
const mem = std.mem;
const Hole = struct { start: usize, end: usize, generated: usize = 0 };
const Call = struct { bytes: Str, holes: []Hole, template: Str };

fn escapeEnd(raw: Str, i: usize) !usize {
    if (mem.startsWith(u8, raw[i..], "\\u{"))
        return (mem.findScalarPos(u8, raw, i + 3, '}') orelse return error.BadEscape) + 1;
    if (i + 1 >= raw.len) return error.BadEscape;
    if (raw[i + 1] == 'x') {
        if (i + 4 >= raw.len) return error.BadEscape;
        return i + 4;
    }
    return i + 2;
}

fn expressionEnd(raw: Str, start: usize) !usize {
    var depth: usize = 0;
    var i = start;
    while (i < raw.len - 1) switch (raw[i]) {
        '(', '[', '{' => {
            depth += 1;
            i += 1;
        },
        ')', ']', '}' => {
            if (depth == 0) return if (raw[i] == '}') i else error.Unbalanced;
            depth -= 1;
            i += 1;
        },
        ':' => {
            if (raw[i + 1] == ':') i += 2 else if (depth == 0) return i else i += 1;
        },
        '\'' => i += @import("../syntax/lex_scan.zig").Scanner(.parser).nextToken(true, raw[i..]).end,
        '/' => {
            if (raw[i + 1] == '/' or raw[i + 1] == '*') {
                i += @import("../syntax/source.zig").comment(raw, i).len;
            } else i += 1;
        },
        else => i += 1,
    };
    return error.Unbalanced;
}

fn split(a: A, raw: Str) !Call {
    if (raw.len < 2 or raw[0] != '"' or raw[raw.len - 1] != '"') return error.BadLiteral;
    var bytes: std.ArrayList(u8) = .empty;
    var holes: std.ArrayList(Hole) = .empty;
    try bytes.appendSlice(a, "format!(\"");
    var i: usize = 1;
    while (i < raw.len - 1) {
        const first = i;
        // Split before unescaping. Copy a whole \u{41} through to format_args!, which decodes it once.
        switch (raw[i]) {
            '\\' => {
                i = try escapeEnd(raw, i);
                // A brace spelled by its code point is text even after format_args! decodes it.
                if (i - first > 2) {
                    const digits = if (raw[first + 1] == 'x') raw[first + 2 .. i] else raw[first + 3 .. i - 1];
                    const cp = std.fmt.parseInt(u21, digits, 16) catch return error.BadEscape;
                    if (cp == '{' or cp == '}') try bytes.append(a, @intCast(cp));
                }
            },
            '{', '}' => {
                if (raw[i + 1] == raw[i]) {
                    i += 2;
                } else {
                    if (raw[i] == '}') return error.Unbalanced;
                    try bytes.append(a, '{');
                    const end = try expressionEnd(raw, i + 1);
                    if (mem.trim(u8, raw[i + 1 .. end], " \t\n\r").len == 0) return error.EmptyHole;
                    try holes.append(a, .{ .start = i + 1, .end = end });
                    i = end;
                    while (i < raw.len and raw[i] != '}') {
                        i = if (raw[i] == '\\') try escapeEnd(raw, i) else i + 1;
                    }
                    if (i == raw.len) return error.Unbalanced;
                    i += 1;
                    try bytes.appendSlice(a, raw[end..i]);
                    continue;
                }
            },
            else => i += 1,
        }
        try bytes.appendSlice(a, raw[first..i]);
    }
    try bytes.append(a, '"');
    const end_template = bytes.items.len;
    for (holes.items) |*hole| {
        // Even an assignment is one positional argument, never a named format argument.
        try bytes.appendSlice(a, ",(");
        hole.generated = bytes.items.len;
        try bytes.appendSlice(a, raw[hole.start..hole.end]);
        try bytes.append(a, ')');
    }
    try bytes.append(a, ')');
    return .{ .bytes = bytes.items, .holes = holes.items, .template = bytes.items["format!(".len..end_template] };
}

fn provider(c: *Crate) !?ids.Def {
    const key = try c.intern("format_macro");
    for (c.diagnosticItems()) |item| if (item.name == key and c.column(item.def, .kind) == .macro) return item.def;
    for (c.foreign.items) |maybe| {
        const lib = maybe orelse continue;
        if (!c.loads(lib.options.id)) continue;
        for (lib.diagnosticItems()) |item| {
            if (item.name == key and lib.column(item.def, .kind) == .macro) return item.def;
        }
    }
    return null;
}

// The generated parentheses must enclose exactly one expression. Otherwise
// format_args! would accept a comma as a tuple or diagnose the whole invocation.
fn valid(c: *Crate, p: Place, args: @import("../syntax/tree.zig").Range) !bool {
    const v = c.view(p.buffer);
    var comma = @backingInt(args.start) + 1;
    while (comma < @backingInt(args.end)) {
        if (@backingInt(args.end) - comma < 3 or v.tokens.tags[comma] != .comma or v.tokens.tags[comma + 1] != .l_paren)
            return error.InvalidInterpolationArguments;
        const first = comma + 2;
        const close = v.mate(first - 1);
        const mark = c.scratch.mark();
        defer c.scratch.rewind(mark);
        const parsed = try @import("../syntax/parse.zig").parse(c.scratch.allocator(), &v.tokens, .expr, first);
        if (parsed.tree.faults().len != 0 or parsed.end != close or parsed.remainder != null) {
            try c.issues.append(c.a, .{
                .place = p,
                .token = @fromBackingInt(first),
                .code = .syntax,
                .text = "write one complete expression inside the braces",
            });
            return false;
        }
        comma = close + 1;
    }
    return true;
}

pub fn expand(c: *Crate, owner: ids.Def, p: Place) !void {
    if (c.output(p) != null) return;
    const v = c.view(p.buffer);
    const token = @backingInt(c.ast(p.buffer).token(p.node));
    const call = split(c.work, v.word(token)) catch |err| return switch (err) {
        error.OutOfMemory => error.OutOfMemory,
        error.EmptyHole => c.fault(p, .syntax, "write the value inside the braces"),
        error.Unbalanced => c.fault(p, .syntax, "close each expression with } and double literal braces"),
        error.BadLiteral, error.BadEscape => c.fault(p, .syntax, "write a string with valid escapes"),
    };
    const d = try provider(c) orelse return c.fault(p, .unresolved_macro, "format");
    // Put the marker last so the byte offsets of the arguments stay relative to format!.
    const bytes = try mem.concat(c.work, u8, &.{ "(", call.bytes, ",||", call.template, ")" });
    for (call.holes) |*hole| hole.generated += 1;
    const pair = try parseCall(c, p, token, .{ .bytes = bytes, .holes = call.holes, .template = call.template }) orelse
        return;
    const tr = c.ast(pair.buffer);
    const invocation: Place = .{ .buffer = pair.buffer, .node = tr.list(tr.as(.expr_tuple, pair.node).elems)[0] };
    const tree = c.ast(invocation.buffer);
    const mac = tree.as(.expr_macro, invocation.node);
    if (!try valid(c, invocation, mac.args)) return;
    try @import("collect.zig").expandBody(c, owner, d, invocation, mac.path, mac.args, .called_expr);
}

fn parseCall(c: *Crate, p: Place, token: u32, call: Call) !?Place {
    const v = c.view(p.buffer);
    const literal = v.origin(token);
    var out = tt.lex(c.work, c.symbols, call.bytes, literal.edition) catch |err| {
        if (err == error.OutOfMemory) return err;
        try c.fault(p, .syntax, "write a complete expression inside each pair of braces");
        return null;
    };
    const spot = try c.find(p, null);
    const base = if (spot) |s| s.offset else 0;
    const starts = try c.work.alloc(u32, out.tokens.tags.len);
    const origins = try c.work.alloc(@import("../syntax/tokens.zig").Tokens.Origin, starts.len);
    out.buffer = @fromBackingInt(@as(u32, @intCast(c.sources().len)));
    const generated = @import("builtin.zig").generatedOrigin(v, token);
    var holes = call.holes;
    for (starts, origins, 0..) |*offset, *o, i| {
        const pos = out.tokens.starts.?.at(i);
        while (holes.len != 0 and pos >= holes[0].generated + (holes[0].end - holes[0].start)) holes = holes[1..];
        o.* = out.origin(@intCast(i));
        offset.* = base;
        if (holes.len != 0 and pos >= holes[0].generated) {
            o.context = literal.context;
            offset.* = try std.math.add(u32, base, @intCast(holes[0].start + (pos - holes[0].generated)));
        } else {
            o.edition = generated.edition;
            if (out.tokens.tags[i] == .str_lit) o.context = literal.context;
        }
    }
    const near = try c.a.create(Near);
    near.* = try .of(c.a, starts);
    out.tokens.starts = near;
    out.tokens.origin = .{ .loose = origins };
    const invocation = try c.parse(out, "", .{ .call = p }, .whole_expr);
    // Macro arguments retain these spans through both format! and format_args!.
    if (spot) |s| {
        var text = s.text.*;
        text.bytes = null;
        try c.texts.put(c.a, invocation.buffer, text);
    }
    const tree = c.ast(invocation.buffer);
    return if (tree.faults().len == 0) invocation else null;
}

test "rust.names text holes preserve expressions and leave escapes for format_args" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const call = try split(arena.allocator(),
        \\"{{\n\" \u{41} {m::f([1,2], |x| { x + 1 }):>w$} {'}'} {':'} }}"
    );
    try std.testing.expectEqualStrings(
        \\format!("{{\n\" \u{41} {:>w$} {} {} }}",(m::f([1,2], |x| { x + 1 })),('}'),(':'))
    , call.bytes);
}

test "rust.names the hash of the places in a file takes its lines once, however many texts have holes" {
    const fixture = struct {
        fn read(_: A, _: Str) !Str {
            return
            \\#![no_core] pub mod pre { pub mod rust_2024 {} } #[prelude_import] use crate::pre::rust_2024::*;
            \\#[macro_export] #[rustc_diagnostic_item="format_macro"] macro_rules! format { ($($x:tt)*) => { 1 } }
            ;
        }
    };
    const Count = struct {
        bytes: usize = 0,

        pub fn update(n: *@This(), bytes: Str) void {
            n.bytes += bytes.len;
        }
    };
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const symbols = try a.create(tt.Symbols);
    try symbols.init(a);
    const front = @import("crate.zig");
    const lib = try front.build(a, .{
        .symbols = symbols,
        .id = @fromBackingInt(0),
        .name = "std",
        .file = "lib",
        .read = fixture.read,
        .edition = .rust2024,
    });
    var counts: [2]Count = @splat(.{});
    for (&counts, [_]usize{ 100, 200 }) |*count, lines| {
        var source: std.ArrayList(u8) = .empty;
        for (0..lines) |i| try source.print(a, "fn f{d}(n: u8) {{ f\"{{n}}\"; }}\n", .{i});
        const c = try front.build(a, .{
            .symbols = symbols,
            .id = @fromBackingInt(1),
            .name = "client",
            .file = "client",
            .source = source.items,
            .read = fixture.read,
            .edition = .blaze2027,
            .libraries = &.{&lib},
        });
        try t.expectEqual(0, c.faults().len);
        c.hashFiles(true, count);
    }
    try t.expect(counts[1].bytes < 3 * counts[0].bytes);
}

test "rust.names text expands at the literal through the library macro and builtin" {
    const fixture = struct {
        fn read(_: A, file: Str) !Str {
            if (mem.eql(u8, file, "lib")) return
            \\#![no_core] pub mod pre { pub mod rust_2024 {} }
            \\#[prelude_import] use crate::pre::rust_2024::*;
            \\#[macro_export] macro_rules! shadow { ($($x:tt)*) => { absent } }
            \\#[macro_export] #[rustc_builtin_macro(format_args)] macro_rules! render {()=>{}}
            \\#[macro_export] #[rustc_diagnostic_item="format_macro"]
            \\macro_rules! format { ($($arg:tt)*) => { $crate::render!($($arg)*) } }
            ;
            return file;
        }
    };
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const symbols = try a.create(tt.Symbols);
    try symbols.init(a);
    const front = @import("crate.zig");
    const lib = try front.build(a, .{
        .symbols = symbols,
        .id = @fromBackingInt(0),
        .name = "std",
        .file = "lib",
        .read = fixture.read,
        .edition = .rust2024,
    });
    try t.expectEqual(0, lib.faults().len);
    const Case = struct {
        source: Str,
        edition: ids.Edition = .blaze2027,
        code: ?@import("defs.zig").Code = null,
        message: ?Str = null,
        library: bool = true,
    };
    for ([_]Case{
        .{ .source =
        \\use std::shadow as format;
        \\mod m { pub fn id(x:u8)->u8{x} }
        \\fn f(n:u8,w:usize){let name = n; f"{{{name}}} {m::id(n + 1):>w$} {(|x| { x })(n)} {'}'} {n is 1} \n \" \u{41}"; }
        },
        .{ .source = "fn f(n:u8){f\"{n} {n + missing:>4}\";}", .code = .unresolved_path, .message = "missing" },
        .{ .source = "fn f(){f\"{}\";}", .code = .syntax, .message = "write the value inside the braces" },
        .{
            .source = "fn f(){f\"{1 +}\";}",
            .code = .syntax,
            .message = "write one complete expression inside the braces",
        },
        .{ .source = "fn f(){f\"x\";}", .library = false, .code = .unresolved_macro, .message = "format" },
        .{ .source = "fn f(){f\"x\";}", .library = false, .edition = .rust2024, .code = .syntax },
        .{ .source = "fn f(){f\"x\";}", .library = false, .edition = .blaze, .code = .syntax },
    }) |case| {
        const c = try front.build(a, .{
            .symbols = symbols,
            .id = @fromBackingInt(1),
            .name = "client",
            .file = case.source,
            .read = fixture.read,
            .edition = case.edition,
            .libraries = if (case.library) &.{&lib} else &.{},
        });
        errdefer std.debug.print("{s}\n", .{case.source});
        if (case.code) |code| {
            try t.expect(c.faults().len != 0);
            const fault = c.faults()[0];
            try t.expectEqual(code, fault.code);
            if (case.message) |message| try t.expectEqualStrings(message, fault.text);
            if (code == .unresolved_path) {
                const spot = try c.find(fault.place, @backingInt(fault.token)) orelse return error.NoHoleSpan;
                try t.expectEqual(mem.indexOf(u8, case.source, "missing").?, spot.offset);
                try t.expectEqual("missing".len, spot.len);
            }
        } else {
            try t.expectEqual(0, c.faults().len);
            try t.expectEqual(1, c.builtins.inputs.count());
        }
    }
}
