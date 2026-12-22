//! Expand conditional attributes before committing effects. A cfg emitted
//! late in the list can remove every earlier attribute on the same owner.
const std = @import("std");
const tree = @import("../syntax/tree.zig");
const ids = @import("../ids.zig");
const defs = @import("defs.zig");
const cfg = @import("cfg.zig");
const tt = @import("tt.zig");
const lexer = @import("../../front/lexer.zig");
const Crate = @import("crate.zig").Crate;
const Place = defs.Place;
const A = std.mem.Allocator;
const Index = tree.Index;
const Str = []const u8;
const Attr = @FieldType(tree.Node, "attr");

pub const Attrs = struct {
    places: []const Place = &.{},
    path: ?Str = null,
    lang: ?ids.Symbol = null,
    diagnostic: ?ids.Symbol = null,
    deferred: bool = false,
    no_std: bool = false,
    no_core: bool = false,
    no_implicit_prelude: bool = false,
    prelude_import: bool = false,
    macro_use: bool = false,
    macro_export: bool = false,
    builtin: ?ids.Symbol = null,
};

fn eq(a: Str, b: Str) bool {
    return std.mem.eql(u8, a, b);
}

pub fn read(c: *Crate, place: Place, list: tree.List) !?Attrs {
    if (list.len == 0) return Attrs{};
    const t = &c.buffers.items[@backingInt(place.buffer)].tree;
    const v = c.view(place.buffer);
    var places: std.ArrayList(Place) = .empty;
    defer places.deinit(c.a);
    try places.ensureTotalCapacityPrecise(c.a, list.len);
    var ranges: std.ArrayList(cfg.Range) = .empty;
    defer ranges.deinit(c.a);
    for (0..list.len) |i| {
        // Re-fetch extra after each insertion of generated nodes.
        const n = t.list(list)[i];
        const at: Place = .{ .buffer = place.buffer, .node = n };
        if (t.tag(n) == .doc) {
            try places.append(c.a, at);
            continue;
        }
        if (t.tag(n) != .attr) {
            try c.fault(at, .invalid_attribute, "attribute");
            continue;
        }
        const attr = t.as(.attr, n);
        const path = t.as(.path, attr.path);
        if (path.global == .no and path.segments.len == 1) {
            const start = @backingInt(t.token(t.list(path.segments)[0]));
            const name = v.word(start);
            if (eq(name, "cfg") or eq(name, "cfg_attr")) {
                ranges.clearRetainingCapacity();
                const keep = cfg.appendActive(c.a, v, start, @backingInt(attr.args.end), c.options.cfg, &ranges) catch |err| {
                    switch (err) {
                        error.OutOfMemory => return error.OutOfMemory,
                        error.InvalidCfg, error.InvalidCfgVersion => try c.fault(at, .invalid_attribute, name),
                        error.CfgRecursionLimit => try c.fault(at, .recursion_limit, name),
                        else => try c.fault(at, .gap, @errorName(err)),
                    }
                    return null;
                };
                if (!keep) return null;
                if (eq(name, "cfg_attr")) {
                    for (ranges.items) |r| {
                        const node = synthetic(c.a, t, v, attr.inner, r) catch |err| switch (err) {
                            error.OutOfMemory => return error.OutOfMemory,
                            error.InvalidAttribute => {
                                try c.fault(at, .invalid_attribute, v.word(r.start));
                                continue;
                            },
                        };
                        try places.append(c.a, .{ .buffer = place.buffer, .node = node });
                    }
                    continue;
                }
            }
        }
        try places.append(c.a, at);
    }
    var out: Attrs = .{};
    for (places.items) |at| {
        if (t.tag(at.node) == .doc) continue;
        try inspect(c, t, v, at, &out);
    }
    out.places = try places.toOwnedSlice(c.a);
    return out;
}

fn synthetic(a: A, t: *tree.Tree, v: tt.View, inner: @FieldType(Attr, "inner"), r: cfg.Range) !Index {
    var start = r.start;
    var end = r.end;
    const tags = v.tokens.tags;
    const wrapped = tags[start] == .kw_unsafe;
    if (wrapped) {
        if (end - start < 4 or tags[start + 1] != .l_paren or v.mate[start + 1] != end - 1) return error.InvalidAttribute;
        start += 2;
        end -= 1;
    }
    const global = tags[start] == .colon_colon;
    var i = start + @as(u32, @intFromBool(global));
    // Segment payloads are one word, so these are the only writes to
    // extra until the complete list has been recorded.
    var segments: tree.List = .{ .start = @intCast(t.extra.items.len) };
    while (true) {
        if (i >= end or !tt.ident(tags[i])) return error.InvalidAttribute;
        const seg = try t.add(a, @fromBackingInt(i), .{ .segment = .{ .args = .none } });
        try t.extra.append(a, @backingInt(seg));
        segments.len += 1;
        i += 1;
        if (i == end or tags[i] != .colon_colon) break;
        i += 1;
    }
    if (i < end) switch (tags[i]) {
        .eq => if (i + 1 == end) return error.InvalidAttribute,
        .l_paren, .l_brace, .l_bracket => if (v.mate[i] != end - 1) return error.InvalidAttribute,
        else => return error.InvalidAttribute,
    };
    const p = try t.add(a, @fromBackingInt(start), .{ .path = .{
        .global = if (global) .yes else .no,
        .qself = .none,
        .trait_len = 0,
        .segments = segments,
    } });
    return t.add(a, @fromBackingInt(r.start), .{ .attr = .{
        .path = p,
        .args = .{ .start = @fromBackingInt(i), .end = @fromBackingInt(end) },
        .inner = inner,
        .is_unsafe = if (wrapped) .yes else .no,
    } });
}

fn inspect(c: *Crate, t: *tree.Tree, v: tt.View, at: Place, out: *Attrs) !void {
    const attr = t.as(.attr, at.node);
    const path = t.as(.path, attr.path);
    const segments = t.list(path.segments);
    if (segments.len == 0) return c.fault(at, .invalid_attribute, "attribute path");
    const name = v.word(@backingInt(t.token(segments[0])));
    const start = @backingInt(attr.args.start);
    const end = @backingInt(attr.args.end);
    const tags = v.tokens.tags;
    if (segments.len != 1 or path.global == .yes) {
        if (isTool(name)) {
            try c.record(.{ .buffer = at.buffer, .node = attr.path }, .{ .res = .tool });
        } else if (c.proc(at) == null) {
            try c.fault(at, .gap, v.word(@backingInt(t.token(segments[segments.len - 1]))));
        }
        return;
    }
    if (eq(name, "path") or eq(name, "lang") or eq(name, "rustc_diagnostic_item")) {
        if (end <= start or tags[start] != .eq) return c.fault(at, .invalid_attribute, name);
        const r = (cfg.Range{ .start = start + 1, .end = end }).ungroup(v);
        if (r.end - r.start != 1 and !eq(name, "path")) {
            out.deferred = true;
            return;
        }
        if (r.end - r.start != 1 or (tags[r.start] != .str_lit and tags[r.start] != .raw_str_lit))
            return c.fault(at, .invalid_attribute, name);
        const value = lexer.unescapeStringLit(c.a, v.word(r.start), @fromBackingInt(@backingInt(tags[r.start]))) catch |e| switch (e) {
            error.OutOfMemory => return error.OutOfMemory,
            error.InvalidLiteral => return c.fault(at, .invalid_attribute, name),
        };
        if (eq(name, "path")) {
            if (out.path != null) return c.fault(at, .duplicate, name);
            out.path = value;
        } else {
            const slot = if (eq(name, "lang")) &out.lang else &out.diagnostic;
            if (slot.* != null) return c.fault(at, .duplicate, name);
            slot.* = try c.symbols.intern(value);
        }
        return;
    }
    if (eq(name, "no_std")) out.no_std = true;
    if (eq(name, "no_core")) out.no_core = true;
    if (eq(name, "no_implicit_prelude")) out.no_implicit_prelude = true;
    if (eq(name, "prelude_import")) {
        out.prelude_import = true;
        return;
    }
    if (eq(name, "rustc_builtin_macro")) {
        if (start == end) {
            out.builtin = .empty;
        } else {
            if (end < start or end - start < 3 or tags[start] != .l_paren or !tt.ident(tags[start + 1]))
                return c.fault(at, .invalid_attribute, name);
            out.builtin = try c.symbols.intern(v.word(start + 1));
        }
        return;
    }
    if (eq(name, "macro_use") or eq(name, "macro_export")) {
        if (eq(name, "macro_use")) out.macro_use = true else out.macro_export = true;
        if (start != end) try c.fault(at, .gap, name);
        return;
    }
    if (isInert(name) or c.proc(at) != null) return;
    if (eq(name, "derive") or eq(name, "derive_const")) {
        if (end < start or end - start < 2 or tags[start] != .l_paren) return c.fault(at, .invalid_attribute, name);
        var i = start + 1;
        while (i < end - 1) {
            if (tags[i] == .colon_colon) i += 1;
            while (true) {
                if (i >= end - 1 or !tt.ident(tags[i])) return c.fault(at, .invalid_attribute, name);
                i += 1;
                if (i >= end - 1 or tags[i] != .colon_colon) break;
                i += 1;
            }
            try c.fault(at, .gap, v.word(i - 1));
            if (i < end - 1 and tags[i] != .comma) return c.fault(at, .invalid_attribute, name);
            i += 1;
        }
        return;
    }
    try c.fault(at, .gap, name);
}

fn isTool(name: Str) bool {
    return eq(name, "clippy") or eq(name, "rustfmt") or eq(name, "diagnostic") or
        eq(name, "rustdoc") or eq(name, "miri") or eq(name, "rust_analyzer");
}

fn isInert(name: Str) bool {
    return std.mem.startsWith(u8, name, "rustc_") or std.meta.stringToEnum(Inert, name) != null;
}

const Inert = enum {
    cfg,
    allow,
    warn,
    deny,
    forbid,
    expect,
    doc,
    feature,
    stable,
    unstable,
    unstable_feature_bound,
    deprecated,
    must_use,
    must_not_suspend,
    @"inline",
    cold,
    optimize,
    target_feature,
    track_caller,
    non_exhaustive,
    repr,
    link,
    link_name,
    link_ordinal,
    link_section,
    linkage,
    no_mangle,
    export_name,
    used,
    thread_local,
    naked,
    no_std,
    no_core,
    no_main,
    no_implicit_prelude,
    no_builtins,
    crate_name,
    crate_type,
    windows_subsystem,
    recursion_limit,
    type_length_limit,
    register_tool,
    automatically_derived,
    fundamental,
    marker,
    may_dangle,
    allow_internal_unstable,
    allow_internal_unsafe,
    panic_handler,
    alloc_error_handler,
    proc_macro,
    proc_macro_derive,
    proc_macro_attribute,
    should_panic,
    ignore,
    instruction_set,
    ffi_returns_twice,
    ffi_pure,
    ffi_const,
    define_opaque,
    coroutine,
    pattern_complexity_limit,
    debugger_visualizer,
    collapse_debuginfo,
};

test "rust.names generated attributes preserve paths, arguments and safety" {
    const testing = std.testing;
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const symbols = try a.create(tt.Symbols);
    try symbols.init(a);
    defer symbols.deinit();
    var t: tree.Tree = .{};
    _ = try t.add(a, @fromBackingInt(0), .{ .root = .{ .items = .{}, .attrs = .{} } });
    const v = try tt.lex(a, symbols,
        \\cfg_attr(true, unsafe(export_name = "foo"), rustfmt::skip, inline(always))
    , .rust2024);
    const ranges = (try cfg.expand(a, v, 0, @intCast(v.tokens.tags.len - 1), .{})).?;
    try testing.expectEqual(3, ranges.len);
    for (ranges, [_]Str{ "export_name", "skip", "inline" }, 0..) |r, name, i| {
        const node = try synthetic(a, &t, v, .inner, r);
        const attr = t.as(.attr, node);
        try testing.expect(attr.inner == .inner);
        try testing.expectEqual(i == 0, attr.is_unsafe == .yes);
        const segments = t.list(t.as(.path, attr.path).segments);
        try testing.expectEqual(i == 1, segments.len == 2);
        try testing.expectEqualStrings(name, v.word(@backingInt(t.token(segments[segments.len - 1]))));
        try testing.expectEqual(i == 1, attr.args.start == attr.args.end);
        try testing.expect(isInert(name) or isTool(v.word(r.start)));
    }
}

test "rust.names forwarded meta and literal fragments in conditional attributes" {
    const fixture = struct {
        fn source(_: A, _: Str) anyerror!Str {
            return
            \\#[rustc_builtin_macro(stringify)] macro_rules! spelling { () => {} }
            \\#[rustc_builtin_macro(concat)] macro_rules! join { () => {} }
            \\macro_rules! prefix { ($s:expr) => { join!("prefix", $s) } }
            \\#[lang = spelling!(example)]
            \\#[rustc_diagnostic_item = join!(spelling!(example), "_tag")]
            \\fn tagged() { let _ = prefix!("suffix"); }
            \\macro_rules! declare {
            \\    ($pred:meta, $width:literal, $key:literal) => {
            \\        #[cfg(all($pred, target_pointer_width = $width))]
            \\        #[cfg_attr($pred, rustc_diagnostic_item = $key)]
            \\        pub struct Item;
            \\    }
            \\}
            \\declare!(not(windows), "64", "kept");
            \\declare!(windows, "64", "wrong_platform");
            \\declare!(unix, "32", "wrong_width");
            ;
        }
    };
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const symbols = try a.create(tt.Symbols);
    try symbols.init(a);
    defer symbols.deinit();
    const c = try @import("crate.zig").build(a, .{
        .symbols = symbols,
        .id = @fromBackingInt(0),
        .name = "sample",
        .file = "lib.rs",
        .read = fixture.source,
        .edition = .rust2021,
        .cfg = cfg.appleSilicon,
    });
    try t.expectEqual(0, c.faults().len);
    try t.expectEqual(1, c.langItems().len);
    try t.expectEqualStrings("example", c.text(c.langItems()[0].name));
    try t.expectEqual(2, c.diagnosticItems().len);
    for (c.diagnosticItems()) |entry| {
        const expected = if (entry.def == c.langItems()[0].def) "example_tag" else "kept";
        try t.expectEqualStrings(expected, c.text(entry.name));
    }
}

const builtin = @import("builtin.zig");
const Tokens = @import("../syntax/tokens.zig").Tokens;
const Tag = @import("../syntax/tokens.zig").Tag;

// Macro imports need the completed item scope. Literal attributes remain
// available during collection, including for builtins used by item macros.
pub fn finish(c: *Crate, d: ids.Def) !void {
    const m = &c.metadata.items[d.index];
    if (!m.deferred) return;
    m.deferred = false;
    for (m.places) |at| {
        const t = c.ast(at.buffer);
        if (t.tag(at.node) != .attr) continue;
        const attr = t.as(.attr, at.node);
        const path = t.as(.path, attr.path);
        if (path.global != .no or path.segments.len != 1) continue;
        const v = c.view(at.buffer);
        const name = v.word(@backingInt(t.token(t.list(path.segments)[0])));
        const lang = eq(name, "lang");
        if (!lang and !eq(name, "rustc_diagnostic_item")) continue;
        const start = @backingInt(attr.args.start);
        const end = @backingInt(attr.args.end);
        if (start >= end or v.tokens.tags[start] != .eq) continue;
        const r = (cfg.Range{ .start = start + 1, .end = end }).ungroup(v);
        if (r.end - r.start == 1) continue;
        const slot = if (lang) &m.lang else &m.diagnostic;
        if (slot.* != null) {
            try c.fault(at, .duplicate, name);
            continue;
        }
        const result = evaluate(c, d, v, r, 0) catch |err| {
            if (err == error.OutOfMemory) return error.OutOfMemory;
            try c.fault(at, .gap, @errorName(err));
            continue;
        };
        if (result.tags.len != 2 or (result.tags[0] != .str_lit and result.tags[0] != .raw_str_lit)) {
            try c.fault(at, .invalid_attribute, name);
            continue;
        }
        const value = lexer.unescapeStringLit(c.a, c.text(result.text[0]), @fromBackingInt(@backingInt(result.tags[0]))) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            error.InvalidLiteral => {
                try c.fault(at, .invalid_attribute, name);
                continue;
            },
        };
        const sym = try c.intern(value);
        slot.* = sym;
        const entries = if (lang) &c.langs else &c.diagnostics;
        try entries.append(c.a, .{ .name = sym, .def = d });
    }
}

fn evaluate(c: *Crate, d: ids.Def, v: tt.View, r: cfg.Range, depth: u32) anyerror!Tokens {
    if (depth >= 64) return error.AttributeRecursionLimit;
    const tags = v.tokens.tags;
    const i = r.start;
    if (r.end - i < 4 or !tt.ident(tags[i]) or tags[i + 1] != .bang or v.mate[i + 2] != r.end - 1)
        return error.UnsupportedAttributeExpression;
    const symbol = v.tokens.text[i];
    const target = c.textual(d, symbol) orelse blk: {
        const res = c.table.resolve(c.scope(d), .macros, &.{symbol}, false) orelse return error.UnresolvedAttributeMacro;
        if (res.unresolved != 0 or res.res != .def) return error.UnresolvedAttributeMacro;
        break :blk res.res.def;
    };
    const key = c.home(target).metadata.items[target.index].builtin orelse return error.NonBuiltinAttributeMacro;
    const name = c.text(if (key == .empty) c.row(target).name else key);
    const args = (cfg.Range{ .start = i + 3, .end = r.end - 1 }).ungroup(v);
    const opts: builtin.Options = .{ .cfg = c.options.cfg, .env = c.options.env };
    return builtin.run(c.a, name, v, args.start, args.end, opts) catch |err| switch (err) {
        error.ExpectedLiteral => {
            const expanded = try eager(c, d, v, args, depth + 1);
            return builtin.run(c.a, name, expanded, 0, @intCast(expanded.tokens.tags.len - 1), opts);
        },
        else => return err,
    };
}

// Delay nested expansion until the resolved builtin requests literals.
// A builtin that consumes raw syntax must see the original token trees.
pub fn eager(c: *Crate, d: ids.Def, v: tt.View, r: cfg.Range, depth: u32) !tt.View {
    const len = r.end - r.start + 1;
    const tags = try c.a.alloc(Tag, len);
    const text = try c.a.alloc(ids.Symbol, len);
    var n: u32 = 0;
    var i = r.start;
    while (i < r.end) {
        const start = i;
        while (i < r.end and v.tokens.tags[i] != .comma) i = v.mate[i] + 1;
        if (i > r.end or i == start) return error.InvalidAttributeArgument;
        const arg = (cfg.Range{ .start = start, .end = i }).ungroup(v);
        if (arg.end - arg.start == 1) {
            tags[n] = v.tokens.tags[arg.start];
            text[n] = v.tokens.text[arg.start];
        } else {
            const result = try evaluate(c, d, v, arg, depth);
            if (result.tags.len != 2) return error.InvalidAttributeArgument;
            tags[n] = result.tags[0];
            text[n] = result.text[0];
        }
        n += 1;
        if (i < r.end) {
            tags[n] = .comma;
            text[n] = .empty;
            n += 1;
            i += 1;
        }
    }
    tags[n] = .eof;
    text[n] = .empty;
    return tt.index(c.a, c.symbols, .{ .tags = tags[0 .. n + 1], .text = text[0 .. n + 1], .edition = v.tokens.edition }, v.buffer);
}
