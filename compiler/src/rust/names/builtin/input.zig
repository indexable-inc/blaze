//! A builtin expression owns the HIR input. Resolve operands in a separate
//! tuple so consumers cannot mistake their types for the expression result.
const std = @import("std");
const IdMap = @import("../../map.zig").Map;
const tt = @import("../tt.zig");
const ids = @import("../../ids.zig");
const Crate = @import("../crate.zig").Crate;
const Place = @import("../defs.zig").Place;
const format = @import("../format.zig");
const assembly = @import("asm.zig");
const tokens = @import("../../syntax/tokens.zig");
const Tokens = tokens.Tokens;
const A = std.mem.Allocator;
const ArrayList = std.ArrayList;
const heap = std.heap;
const mem = std.mem;
const testing = std.testing;
const Input = union(enum) { format: format.Input, assembly: assembly.Input };
const proc = @import("../proc.zig");
pub const Included = struct { file: Str, source: Str };
const Diagnostic = struct { owner: ids.Crate, name: ids.Symbol };
pub const State = struct {
    legacy: IdMap(Diagnostic, ids.Def) = .empty,
    attributes: @import("attributes.zig").State = .{},
    diagnostics: @import("special.zig").Diagnostics = .{},
    offsets: IdMap(Place, Offset) = .empty,
    tests: ArrayList(struct { place: Place, kind: enum { unit, bench, case } }) = .empty,
    helpers: IdMap(ids.Crate, @import("derive.zig").Helpers) = .empty,
    checked: usize = 0,
    discriminants: IdMap(ids.Crate, ids.Def) = .empty,
    inputs: IdMap(ids.Span, Input) = .empty,
};

const Builder = struct {
    c: *Crate,
    v: tt.View,
    target: ids.Buffer,
    tags: ArrayList(tokens.Tag) = .empty,
    text: ArrayList(ids.Symbol) = .empty,
    origins: ArrayList(Tokens.Origin) = .empty,

    /// A token of the builtin's own, resolved as the one at `at` is.
    fn one(b: *Builder, tag: tokens.Tag, sym: ids.Symbol, at: u32) !void {
        const span = b.mark();
        try b.tags.append(b.c.work, tag);
        try b.text.append(b.c.work, sym);
        var o = builtin.generatedOrigin(b.v, at);
        o.joint = false;
        // Nobody wrote it, so its place is the call and not the argument.
        o.span = span;
        try b.origins.append(b.c.work, o);
    }

    fn copy(b: *Builder, start: u32, end: u32) !void {
        try b.tags.appendSlice(b.c.work, b.v.tokens.tags[start..end]);
        b.v.tokens.text.copy(try b.text.addManyAsSlice(b.c.work, end - start), start);
        for (start..end) |i| try b.origins.append(b.c.work, b.v.origin(@intCast(i)));
    }

    fn mark(b: *Builder) ids.Span {
        return .{ .buffer = b.target, .token = @intCast(b.tags.items.len) };
    }

    fn operand(b: *Builder, r: anytype) !void {
        try b.copy(r.start, r.end);
        try b.one(.comma, .empty, r.start);
    }

    fn input(b: *Builder, at: u32, x: Input) !void {
        try b.one(.ident, try b.c.intern("builtin"), at);
        try b.one(.pound, .empty, at);
        try b.c.builtins.inputs.put(b.c.a, b.mark(), x);
        try b.one(.ident, try b.c.intern(@tagName(x)), at);
        try b.one(.l_paren, .empty, at);
        try b.one(.l_paren, .empty, at);
        switch (x) {
            .format => |f| for (f.args) |arg| switch (arg) {
                .expr => |e| try b.operand(e),
                .capture => |s| {
                    try b.one(.ident, s, f.literal);
                    try b.one(.comma, .empty, f.literal);
                },
            },
            .assembly => |s| for (s.ranges) |r| {
                if (!r.constant) {
                    try b.operand(r);
                    continue;
                }
                try b.one(.kw_const, try b.c.intern("const"), r.start);
                try b.one(.l_brace, .empty, r.start);
                try b.copy(r.start, r.end);
                try b.one(.r_brace, .empty, r.start);
                try b.one(.comma, .empty, r.start);
            },
        }
        try b.one(.r_paren, .empty, at);
        try b.one(.r_paren, .empty, at);
    }

    fn finish(b: *Builder, at: u32) !Tokens {
        try b.one(.eof, .empty, at);
        return .{
            .tags = b.tags.items,
            .text = .{ .all = b.text.items },
            .origin = .{ .loose = b.origins.items },
            .edition = b.origins.items[b.origins.items.len - 1].edition,
        };
    }
};

pub fn lang(c: *const Crate, h: *const Crate, word: Str) ?ids.Def {
    for (h.langItems()) |x| if (mem.eql(u8, h.text(x.name), word)) return x.def;
    for (c.options.libraries) |lib| for (lib.langItems()) |x| if (mem.eql(u8, lib.text(x.name), word)) return x.def;
    return null;
}

fn legacyPanic(b: *Builder, h: *const Crate, key: Str, start: u32, end: u32) !void {
    const c = b.c;
    const name = try c.intern(key);
    const id: Diagnostic = .{ .owner = h.options.id, .name = name };
    const d = c.builtins.legacy.get(id) orelse blk: {
        for (h.diagnosticItems()) |item| {
            if (item.name != name or h.column(item.def, .kind) != .macro) continue;
            try c.builtins.legacy.put(c.a, id, item.def);
            break :blk item.def;
        }
        return error.MissingEditionPanic;
    };
    // The diagnostic item selects the macro. Its invocation is an expression even in statement position.
    try b.one(.l_paren, .empty, start);
    try c.direct.put(c.a, b.mark(), d);
    try b.one(.ident, c.column(d, .name), start);
    try b.one(.bang, .empty, start);
    try b.one(.l_paren, .empty, start);
    try b.copy(start, end);
    try b.one(.r_paren, .empty, end);
    try b.one(.r_paren, .empty, end);
}

pub fn expand(
    c: *Crate,
    h: *const Crate,
    scope: ids.Def,
    p: Place,
    key: anytype,
    start: u32,
    end: u32,
    target: ids.Buffer,
) !Tokens {
    const v = c.view(p.buffer);
    var b: Builder = .{ .c = c, .v = v, .target = target };
    switch (key) {
        .@"asm", .naked_asm, .global_asm => {
            const x = try assembly.parseIn(
                .{ .c = c, .owner = scope, .place = p },
                c.a,
                v,
                start,
                end,
                if (key == .@"asm") .inline_ else if (key == .naked_asm) .naked else .global,
            );
            try b.input(start, .{ .assembly = x });
            if (key == .global_asm) {
                if (c.ast(p.buffer).tag(p.node) != .item_macro_call) return error.ExpectedGlobalAssemblyItem;
                const tokens_out = try tt.index(c.work, c.symbols, try b.finish(end), target);
                const out = try c.parse(tokens_out, p, .expansion, .whole_expr);
                _ = try c.add(
                    .{
                        .kind = .global_asm,
                        .parent = scope,
                        .place = out,
                        .name = .empty,
                        .vis = .{ .restricted = scope },
                    },
                    .{},
                );
                return error.BuiltinReported;
            }
        },
        .format_args, .format_args_nl, .const_format_args => try b.input(start, .{ .format = try formatted(
            c,
            scope,
            p,
            v,
            start,
            end,
            key == .format_args_nl,
        ) }),
        .assert, .core_panic, .std_panic, .unreachable_ => {
            // Use the invocation's edition, even when the message tokens
            // were forwarded from a different edition by a macro.
            const edition = v.tokens.editionAt(@backingInt(c.ast(p.buffer).token(p.node)));
            if (edition == .rust2015 or edition == .rust2018) {
                const diagnostic: ?Str = switch (key) {
                    .core_panic => "core_panic_2015_macro",
                    .std_panic => "std_panic_2015_macro",
                    .unreachable_ => "unreachable_2015_macro",
                    else => null,
                };
                if (diagnostic) |item| {
                    try legacyPanic(&b, h, item, start, end);
                    return b.finish(end);
                }
            }
            var msg = start;
            var predicate_end = start;
            if (key == .assert) {
                if (start >= end) return error.MissingPredicate;
                var parsed = try parser.parse(c.work, &v.tokens, .expr, start);
                defer parsed.tree.deinit(c.work);
                if (parsed.tree.faults().len != 0 or
                    parsed.end <= start or
                    parsed.end > end or
                    (parsed.end < end and v.tokens.tags[parsed.end] != .comma))
                {
                    return error.InvalidPredicate;
                }
                predicate_end = parsed.end;
                msg = if (predicate_end == end) end else predicate_end + 1;
                try b.one(.kw_if, try c.intern("if"), start);
                try b.one(.bang, .empty, start);
                try b.one(.l_paren, .empty, start);
                try b.copy(start, parsed.end);
                try b.one(.r_paren, .empty, start);
                try b.one(.l_brace, .empty, start);
                // Before 2021 an assertion message may be an arbitrary payload.
                if (msg != end and (edition == .rust2015 or edition == .rust2018)) {
                    const provider = if (c.table.macro_prelude) |root| c.home(root) else h;
                    const item = if (provider == h) "core_panic_2015_macro" else "std_panic_2015_macro";
                    try legacyPanic(&b, provider, item, msg, end);
                    try b.one(.r_brace, .empty, start);
                    return b.finish(end);
                }
            }
            const plain = msg == end;

            const shown = if (key == .unreachable_) null else try displayed(c.work, v, msg, end);
            const callee = lang(
                c,
                h,
                if (plain) "panic" else if (shown != null) "panic_display" else "panic_fmt",
            ) orelse return error.MissingLanguageItem;
            var args = if (plain or shown != null) null else try formatted(c, scope, p, v, msg, end, false);
            if (args) |f| {
                if (key == .unreachable_) {
                    const texts = try c.a.dupe(ids.Symbol, f.texts);
                    texts[0] = try c.intern(try mem.concat(
                        c.work,
                        u8,
                        &.{ "internal error: entered unreachable code: ", c.text(texts[0]) },
                    ));
                    args.?.texts = texts;
                }
            }
            try c.direct.put(c.a, b.mark(), callee);
            try b.one(.ident, c.column(callee, .name), start);
            try b.one(.l_paren, .empty, start);
            if (shown) |last| {
                try b.one(.amp, .empty, msg);
                try b.one(.l_paren, .empty, msg);
                try b.copy(msg + 2, last);
                try b.one(.r_paren, .empty, msg);
            } else if (args) |f| {
                try b.input(msg, .{ .format = f });
            } else if (key == .assert) {
                const text = try mem.concat(
                    c.work,
                    u8,
                    &.{ "assertion failed: ", try builtin.stringify(c.work, v, start, predicate_end) },
                );
                try b.one(.str_lit, try c.intern(try builtin.quote(c.work, text, false)), start);
            } else try b.one(
                .str_lit,
                try c.intern(if (key == .unreachable_)
                    "\"internal error: entered unreachable code\""
                else
                    "\"explicit panic\""),
                start,
            );
            try b.one(.r_paren, .empty, start);
            if (key == .assert) try b.one(.r_brace, .empty, start);
        },
        else => return error.UnsupportedBuiltin,
    }
    return b.finish(end);
}

const builtin = @import("../builtin.zig");
const Str = []const u8;

/// Where the value of a `"{}", value` message ends. A constant may panic with such a message.
fn displayed(a: A, v: tt.View, msg: u32, end: u32) !?u32 {
    if (end - msg < 3 or v.tokens.tags[msg] != .str_lit or v.tokens.tags[msg + 1] != .comma) return null;
    if (!mem.eql(u8, v.word(msg), "\"{}\"")) return null;
    var parsed = try parser.parse(a, &v.tokens, .expr, msg + 2);
    defer parsed.tree.deinit(a);
    if (parsed.tree.faults().len != 0 or parsed.end <= msg + 2 or parsed.end > end) return null;
    const last = parsed.end == end or (parsed.end + 1 == end and v.tokens.tags[parsed.end] == .comma);
    return if (last) parsed.end else null;
}

fn formatted(c: *Crate, scope: ids.Def, p: Place, v: tt.View, start: u32, end: u32, newline: bool) !format.Input {
    return format.arguments(c.a, v, start, end, newline) catch |err| {
        if (err != error.ExpectedFormatLiteral) return err;
        const stop = try delimiter(v, start, end);
        const text = try message(c, scope, p, v, start, stop);
        return format.decoded(c.a, v, start, stop, end, text, newline, false);
    };
}

pub fn delimiter(v: tt.View, start: u32, end: u32) !u32 {
    var i = start;
    while (i < end) : (i += 1) switch (v.tokens.tags[i]) {
        .comma => break,
        .l_paren, .l_brace, .l_bracket, .open_none => {
            if (v.mate(i) <= i or v.mate(i) >= end) return error.InvalidDelimiter;
            i = v.mate(i);
        },
        else => {},
    };
    return i;
}

/// The text of a builtin argument or attribute value. Only the builtin itself consumes a level.
pub fn message(c: *Crate, scope: ids.Def, p: Place, v: tt.View, start: u32, end: u32) !Str {
    const depth = c.macroDepth(p.buffer);
    const enclosing = if (c.ast(p.buffer).tag(p.node) == .attr) depth else depth + 1;
    return part(c, scope, p, v, start, end, enclosing, false);
}

pub fn join(c: *Crate, scope: ids.Def, p: Place, v: tt.View, start: u32, end: u32, depth: usize) anyerror!Str {
    var out: ArrayList(u8) = .empty;
    var i = start;
    while (i < end) {
        const stop = try delimiter(v, i, end);
        try out.appendSlice(c.a, try part(c, scope, p, v, i, stop, depth, true));
        i = stop + 1;
    }
    return out.items;
}

fn part(
    c: *Crate,
    scope: ids.Def,
    p: Place,
    v: tt.View,
    start: u32,
    end: u32,
    depth: usize,
    scalar: bool,
) anyerror!Str {
    const tags = v.tokens.tags;
    var first = start;
    var last = end;
    while (first < last and tags[first] == .open_none and v.mate(first) == last - 1) {
        first += 1;
        last -= 1;
    }
    if (first >= last) return error.ExpectedLiteral;
    if (last - first == 1 or tags[first] == .minus) {
        if (scalar) return builtin.concat(c.a, v, first, last, false);
        return builtin.decode(c.a, v, first);
    }
    var i = first;
    const collect = @import("../collect.zig");
    const global = tags[i] == .colon_colon;
    if (global) i += 1;
    if (i >= last) return error.ExpectedFormatLiteral;
    const site = collect.definition(c, v.tokens.context(i));
    var path: ArrayList(ids.Symbol) = .empty;
    while (i < last and tt.ident(tags[i])) {
        try path.append(c.a, try c.intern(v.word(i)));
        i += 1;
        if (i >= last or tags[i] != .colon_colon) break;
        i += 1;
    }
    if (path.items.len == 0 or last - i < 3 or tags[i] != .bang or v.mate(i + 1) != last - 1) {
        return error.ExpectedFormatLiteral;
    }
    if (path.items.len == 1 and !global and !collect.opaqueMark(c, site)) {
        if (c.reader.find(c, scope, path.items[0], v.tokens.context(first))) |d| {
            return eager(c, scope, p, d, v, first, i + 2, last - 1, depth, scalar);
        }
    }
    const r = collect.bangPath(
        c,
        c.scope(scope),
        site,
        path.items,
        if (global) c.absolute(v.tokens.editionAt(first)) else .scope,
    ) orelse {
        if (c.options.edition != .blaze2027 or global or collect.opaqueMark(c, site) or
            (c.reader != .body and !c.eager_discovery)) return error.UnresolvedEagerMacro;
        const hit = try c.foundMacro(c.scope(scope), path.items, p, .call) orelse return error.UnresolvedEagerMacro;
        if (hit == .err) return error.BuiltinReported;
        return eager(c, scope, p, hit.def, v, first, i + 2, last - 1, depth, scalar);
    };
    if (r.unresolved != 0 or r.res != .def) return error.UnresolvedEagerMacro;
    return eager(c, scope, p, r.res.def, v, first, i + 2, last - 1, depth, scalar);
}

pub fn readInclude(a: A, read: @import("../modules.zig").Read, file: Str, path: Str, bytes: bool) !Included {
    if (mem.findScalar(u8, path, 0) != null) return error.InvalidIncludePath;
    const abs = try @import("../modules.zig").join(a, std.fs.path.dirname(file) orelse "", path);
    const contents = try read(a, abs);
    if (!bytes and !std.unicode.utf8ValidateSlice(contents)) return error.InvalidUtf8;
    return .{ .file = abs, .source = contents };
}

pub const Variable = struct {
    key: Str,
    value: ?Str,
    diagnostic: ?Str,

    pub fn required(v: Variable, c: *Crate, p: Place) !Str {
        if (v.value) |value| return value;
        if (c.outside_body_key.without.len != 0) return error.UndefinedEnvironmentVariable;
        const reason = v.diagnostic orelse
            try std.fmt.allocPrint(c.a, "environment variable `{s}` is not defined", .{v.key});
        try c.fault(p, .missing_env, reason);
        return error.BuiltinReported;
    }
};

pub fn variable(
    c: *Crate,
    scope: ids.Def,
    p: Place,
    v: tt.View,
    start: u32,
    end: u32,
    depth: usize,
    optional: bool,
) !Variable {
    const last = if (end > start and v.tokens.tags[end - 1] == .comma) end - 1 else end;
    if (start >= last) return error.MissingVariable;
    const stop = try delimiter(v, start, last);
    const key = try part(c, scope, p, v, start, stop, depth, false);
    var diagnostic: ?Str = null;
    if (stop < last) {
        if (optional or try delimiter(v, stop + 1, last) != last) return error.ExpectedLiteral;
        diagnostic = try part(c, scope, p, v, stop + 1, last, depth, false);
    }
    const value = for (c.outside_body_key.env) |entry| {
        if (mem.eql(u8, key, entry.key)) break entry.value;
    } else null;
    return .{ .key = key, .value = value, .diagnostic = diagnostic };
}

fn eager(
    c: *Crate,
    scope: ids.Def,
    p: Place,
    d: ids.Def,
    v: tt.View,
    first: u32,
    begin: u32,
    stop: u32,
    depth: usize,
    scalar: bool,
) anyerror!Str {
    // The last path segment precedes the bang and opening delimiter.
    if (try c.macroRefused(p, v, begin - 3, d, false)) return error.BuiltinReported;
    if (depth >= @import("../../recursion.zig").ofCrate(c)) return error.EagerRecursionLimit;
    const name = if (c.home(d).metadata.items[d.index].builtin) |key|
        c.text(if (key == .empty) c.column(d, .name) else key)
    else
        "";
    if (name.len == 0 or mem.eql(u8, name, "cfg_select") or (scalar and mem.eql(u8, name, "cfg"))) {
        var needs: @import("../cfg.zig").Needs = .{};
        const out = if (name.len != 0)
            try builtin.run(c.work, name, v, begin, stop, .{ .cfg = c.outside_body_key.cfg, .needs = &needs })
        else if (proc.of(c, d, .function))
            try proc.nested(
                c,
                c.outside_body_key.expander orelse return error.MissingMacroOutput,
                d,
                p,
                v,
                first,
                begin,
                stop,
            ) orelse return error.BuiltinReported
        else
            try @import("../collect.zig").declarative(c, d, v, begin, stop);
        // The predicate can stand in text of its own, so a feature it lacks is told at the builtin's call.
        var asked = needs.iterator();
        while (asked.next()) |x| x.value.* = @backingInt(c.ast(p.buffer).token(p.node));
        try c.gate(p, &needs);
        const expanded = try tt.index(c.work, c.symbols, out, v.buffer);
        // An expression takes one `;` after what a macro wrote.
        const end = out.tags.len - 1;
        const semi = end > 1 and out.tags[end - 1] == .semi;
        return part(c, scope, p, expanded, 0, @intCast(end - @intFromBool(semi)), depth + 1, scalar);
    }
    if (mem.eql(u8, name, "stringify")) return builtin.stringify(c.a, v, begin, stop);
    if (mem.eql(u8, name, "concat")) return join(c, scope, p, v, begin, stop, depth + 1);
    if (mem.eql(u8, name, "env")) {
        const resolved = try variable(c, scope, p, v, begin, stop, depth + 1, false);
        return resolved.required(c, p);
    }
    if (mem.eql(u8, name, "include_str")) {
        const last = if (stop > begin and v.tokens.tags[stop - 1] == .comma) stop - 1 else stop;
        const path = try part(c, scope, p, v, begin, last, depth + 1, false);
        const included = try readInclude(
            c.a,
            c.options.read,
            (try position(c, v.buffer, first)).text.file,
            path,
            false,
        );
        try c.raw.append(c.a, included.file);
        return included.source;
    }
    if (begin != stop) return error.UnsupportedEagerMacro;
    if (mem.eql(u8, name, "module_path")) return builtin.moduleName(c, c.table.enclosingModule(c.scope(scope)));
    if (mem.eql(u8, name, "file") or (scalar and (mem.eql(u8, name, "line") or mem.eql(u8, name, "column"))))
        return location(c, v.buffer, first, name);
    return error.UnsupportedEagerMacro;
}

const tree = @import("../../syntax/tree.zig");
const parser = @import("../../syntax/parse.zig");
pub const Offset = struct { ty: Place, fields: []const ids.Symbol };

pub fn slice(a: A, v: tt.View, start: u32, end: u32) !Tokens {
    const tags = try a.dupe(tokens.Tag, v.tokens.tags[start .. end + 1]);
    const words = try a.alloc(ids.Symbol, tags.len);
    v.tokens.text.copy(words, start);
    const origins = try a.alloc(Tokens.Origin, tags.len);
    for (origins, start..) |*o, i| o.* = v.origin(@intCast(i));
    tags[tags.len - 1] = .eof;
    words[words.len - 1] = .empty;
    return .{
        .tags = tags,
        .text = .{ .all = words },
        .origin = .{ .loose = origins },
        .edition = v.tokens.editionAt(start),
    };
}

pub fn pattern(a: A, v: tt.View, start: u32, end: u32) !Tokens {
    if (start >= end) return error.MissingPatternType;
    const out = try slice(a, v, start, end);
    var parsed = try parser.parse(a, &out, .whole_ty, 0);
    defer parsed.tree.deinit(a);
    if (parsed.tree.faults().len != 0 or parsed.node == .none or parsed.tree.tag(parsed.node) != .ty_pattern) {
        return error.InvalidPatternType;
    }
    return out;
}

pub fn expression(c: *Crate, p: Place, x: @FieldType(tree.Node, "expr_builtin")) !?Place {
    const v = c.view(p.buffer);
    if (c.builtins.diagnostics.direct_constants.contains(.{ .buffer = p.buffer, .token = @backingInt(x.name) }) or
        c.builtins.inputs.contains(.{ .buffer = p.buffer, .token = @backingInt(x.name) }))
    {
        const operands = try slice(c.work, v, @backingInt(x.args.start), @backingInt(x.args.end));
        return try c.parse(try tt.index(c.work, c.symbols, operands, p.buffer), p, .fragment, .whole_expr);
    }
    const name = v.word(@backingInt(x.name));
    if (!mem.eql(u8, name, "offset_of")) {
        try c.fault(p, .gap, name);
        return null;
    }
    const result = offset(c, p, @backingInt(x.args.start), @backingInt(x.args.end)) catch |err| {
        if (err == error.OutOfMemory) return error.OutOfMemory;
        try c.fault(p, .gap, @errorName(err));
        return null;
    };
    try c.builtins.offsets.put(c.a, p, result);
    return result.ty;
}

fn offset(c: *Crate, p: Place, start: u32, end: u32) !Offset {
    const v = c.view(p.buffer);
    const tags = v.tokens.tags;
    if (start >= end) return error.MissingOffsetType;
    var parsed = try parser.parse(c.work, &v.tokens, .ty, start);
    defer parsed.tree.deinit(c.work);
    const comma = parsed.end;
    if (parsed.tree.faults().len != 0 or comma <= start or comma >= end or tags[comma] != .comma) {
        return error.InvalidOffsetType;
    }
    var fields: ArrayList(ids.Symbol) = .empty;
    var i = comma + 1;
    var need = true;
    while (i < end) : (i += 1) {
        if (tags[i] == .open_none or tags[i] == .close_none) continue;
        if (!need) {
            if (tags[i] == .comma and i + 1 == end) break;
            if (tags[i] != .dot) return error.InvalidOffsetSeparator;
            need = true;
            continue;
        }
        const word = v.word(i);
        if (tags[i] == .int_lit or tags[i] == .float_lit) {
            var parts = mem.splitScalar(u8, word, '.');
            while (parts.next()) |s| {
                if (s.len == 0 or mem.indexOfNone(u8, s, "0123456789") != null) return error.InvalidOffsetIndex;
                try fields.append(c.a, try c.intern(s));
            }
        } else if (tokens.isIdentLike(tags[i])) {
            try fields.append(c.a, try c.intern(word));
        } else return error.InvalidOffsetField;
        need = false;
    }
    if (need) return error.MissingOffsetField;
    const ty = try tt.index(c.work, c.symbols, try slice(c.work, v, start, comma), p.buffer);
    return .{ .ty = try c.parse(ty, p, .fragment, .whole_ty), .fields = fields.items };
}

test "rust.builtin nested offset fields and pattern types" {
    const fixture = struct {
        fn read(_: A, _: Str) anyerror!Str {
            return
            \\#[rustc_builtin_macro(pattern_type)] pub macro refined($t:tt){}
            \\type Positive=refined!(i32 is 1..);
            \\struct S<T>(T);
            \\fn f<T>() {let _=builtin # offset_of(S<(T,T)>,0.1);}
            \\struct R{raw:u8}
            \\fn g() {let _=builtin # offset_of(R,raw);}
            ;
        }
    };
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const symbols = try a.create(tt.Symbols);
    try symbols.init(a);
    defer symbols.deinit();
    const c = try @import("../crate.zig").build(a, .{
        .symbols = symbols,
        .id = @fromBackingInt(0),
        .name = "sample",
        .file = "src/lib.rs",
        .read = fixture.read,
        .edition = .rust2024,
    });
    for (c.faults()) |f| std.debug.print("{s} {s}\n", .{ @tagName(f.code), f.text });
    try testing.expectEqual(0, c.faults().len);
    var it = c.builtins.offsets.valueIterator();
    var found: usize = 0;
    // A weak keyword is a field's name too.
    while (it.next()) |value| : (found += 1) switch (value.fields.len) {
        1 => try testing.expectEqual(try c.intern("raw"), value.fields[0]),
        else => try testing.expectEqualSlices(ids.Symbol, &.{ try c.intern("0"), try c.intern("1") }, value.fields),
    };
    try testing.expectEqual(2, found);
}

/// A token's place in a file, by `Crate.whence`.
pub const Position = struct { text: *const @import("../text.zig").Text, byte: u32, at: ids.Span };

pub fn position(c: *const Crate, buf: ids.Buffer, at: u32) !Position {
    const w = try c.whence(buf, at);
    const starts = c.sources()[@backingInt(w.buffer)].tokens.starts orelse return error.MissingLocation;
    const text = c.texts.getPtr(w.buffer) orelse return error.MissingLocation;
    if (w.token >= starts.len() or starts.at(w.token) > text.len) return error.InvalidOffset;
    return .{ .text = text, .byte = starts.at(w.token), .at = w };
}

pub fn location(c: *Crate, buf: ids.Buffer, at: u32, name: Str) !Str {
    const p = try position(c, buf, at);
    if (mem.eql(u8, name, "file")) {
        return if (c.options.printed) |printed| printed.file(c.a, p.text.file) else p.text.file;
    }
    const where = p.text.noted(p.byte);
    const what: Crate.Line.What = if (mem.eql(u8, name, "line")) .line else .column;
    const line: Crate.Line = .{ .token = p.at.token, .what = what, .is = switch (what) {
        .line => where.line,
        .column => where.column,
    } };
    const list = try c.lines.getOrPutValue(c.a, p.at.buffer, .empty);
    try list.value_ptr.append(c.a, line);
    return std.fmt.allocPrint(c.a, "{d}", .{line.is});
}

test "rust.builtin panic payloads obey the call edition and diagnostic identity" {
    const fixture = struct {
        fn read(_: A, _: Str) anyerror!Str {
            return
            \\#[rustc_builtin_macro(std_panic)] pub macro stop($t:tt){}
            \\#[rustc_diagnostic_item="std_panic_2015_macro"] pub macro old($x:expr){$x}
            \\#[lang="panic_fmt"] fn report(x:&str)->!{loop{}}
            \\#[lang="panic"] fn plain(x:&str)->!{loop{}}
            \\#[rustc_builtin_macro(assert)] pub macro check($t:tt){}
            \\#[rustc_diagnostic_item="core_panic_2015_macro"] pub macro payload($x:expr){{let _=$x;}}
            \\fn f(s:&str){stop!(s);stop!("literal {absent}");check!(false,s);check!(false,"{absent}");check!(false,);check!(true);}
            ;
        }
    };
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const syms = try a.create(tt.Symbols);
    try syms.init(a);
    defer syms.deinit();
    for ([_]ids.Edition{ .rust2018, .rust2021 }) |edition| {
        const c = try @import("../crate.zig").build(a, .{
            .symbols = syms,
            .id = @fromBackingInt(0),
            .name = "sample",
            .file = "lib.rs",
            .read = fixture.read,
            .edition = edition,
        });
        try t.expectEqual(@as(usize, if (edition == .rust2018) 0 else 4), c.faults().len);
        try t.expectEqual(@as(usize, if (edition == .rust2018) 0 else 2), c.builtins.inputs.count());
        var messages: usize = 0;
        for (c.sources()[1..]) |src| {
            for (0..src.tokens.text.len()) |i| {
                if (mem.startsWith(u8, c.text(src.tokens.text.at(i)), "\"assertion failed: ")) messages += 1;
            }
        }
        try t.expectEqual(2, messages);
    }
}

test "rust.builtin legacy panic payloads count the diagnostic macro without charging the predicate" {
    const front = @import("../crate.zig");
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const syms = try a.create(tt.Symbols);
    try syms.init(a);
    defer syms.deinit();
    const macros = try a.create(Crate);
    macros.* = try front.build(a, .{
        .symbols = syms,
        .id = @fromBackingInt(0),
        .name = "m",
        .file = proc.Fake.macros,
        .read = proc.Fake.read,
        .edition = .rust2018,
    });
    try testing.expectEqual(0, macros.faults().len);
    for ([_]Str{ "2", "3" }, [_]u32{ 1, 3 }) |limit, expected| {
        var fake: proc.Fake = .{ .a = a };
        const source = try mem.concat(a, u8, &.{
            "#![recursion_limit = \"", limit, "\"]\n",
            \\#[rustc_builtin_macro(std_panic)] pub macro stop($t:tt){}
            \\#[rustc_builtin_macro(assert)] pub macro check($t:tt){}
            \\#[rustc_diagnostic_item="std_panic_2015_macro"] pub macro old($x:expr){$x}
            \\#[rustc_diagnostic_item="core_panic_2015_macro"] pub macro payload($x:expr){{let _=$x;}}
            \\fn f(){
            \\    macro_rules! old { ($e:expr) => {0} }
            \\    macro_rules! payload { ($e:expr) => {0} }
            \\    stop!(m::build!(7));
            \\    check!(m::build!(true),m::build!(8));
            \\}
        });
        const c = try front.build(a, .{
            .symbols = syms,
            .id = @fromBackingInt(1),
            .name = "sample",
            .file = "lib.rs",
            .source = source,
            .read = proc.Fake.read,
            .edition = .rust2018,
            .deps = &.{.{ .name = "m", .crate = macros }},
            .expander = .{ .context = &fake, .run = proc.Fake.run },
        });
        errdefer for (c.faults()) |fault| std.debug.print("{t} {s}\n", .{ fault.code, fault.text });
        try testing.expectEqual(expected, fake.batches);
        try testing.expectEqual(3 - expected, c.faults().len);
        for (c.faults()) |fault| try testing.expectEqual(.recursion_limit, fault.code);
        if (expected == 1) try testing.expectEqualStrings("true", fake.inputs.items[0]);
    }
}

test "rust.builtin a wrapped legacy panic may use its unstable helper but a caller may not" {
    const front = @import("../crate.zig");
    const stability = @import("../stability.zig");
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const syms = try a.create(tt.Symbols);
    try syms.init(a);
    defer syms.deinit();
    const lib = try a.create(Crate);
    lib.* = try front.build(a, .{
        .symbols = syms,
        .id = @fromBackingInt(0),
        .name = "support",
        .file = "support.rs",
        .source =
        \\#[rustc_builtin_macro(std_panic)] pub macro stop($t:tt){}
        \\#[unstable(feature="edition_panic", issue="none")]
        \\#[rustc_diagnostic_item="std_panic_2015_macro"] pub macro old($x:expr){$x}
        ,
        .read = proc.Fake.read,
        .edition = .rust2018,
    });
    try testing.expectEqual(0, lib.faults().len);
    const c = try front.build(a, .{
        .symbols = syms,
        .id = @fromBackingInt(1),
        .name = "app",
        .file = "lib.rs",
        .source =
        \\macro_rules! wrap { () => { support::stop!("oops") } }
        \\fn f() { wrap!(); support::old!("direct"); }
        ,
        .read = proc.Fake.read,
        .edition = .rust2018,
        .deps = &.{.{ .name = "support", .crate = lib }},
    });
    try testing.expectEqual(0, c.faults().len);
    var uses: ArrayList(stability.Use) = .empty;
    try stability.uses(a, &c, &uses);
    try testing.expectEqual(1, uses.items.len);
    try testing.expectEqualStrings("edition_panic", c.text(uses.items[0].feature));
    try testing.expectEqual(0, @backingInt(uses.items[0].place.buffer));
}

test "rust.builtin environment arguments expand keys and diagnostics before lookup" {
    const fixture = struct {
        fn read(_: A, path: Str) !Str {
            if (mem.eql(u8, path, "src/keys/name")) return "ab";
            if (!mem.eql(u8, path, "src/lib.rs")) return error.UnexpectedFile;
            return
            \\#[rustc_builtin_macro(env)] macro_rules! value {()=>{}}
            \\#[rustc_builtin_macro(option_env)] macro_rules! maybe {()=>{}}
            \\#[rustc_builtin_macro(concat)] macro_rules! join {()=>{}}
            \\#[rustc_builtin_macro(compile_error)] macro_rules! reject {()=>{}}
            \\enum Choice<T> { #[lang="Some"] Present(T), #[lang="None"] Missing }
            \\#[rustc_builtin_macro(include_str)] macro_rules! text {()=>{}}
            \\reject!(value!(text!(join!("keys/","name"),),"unused",));
            \\fn f(){
            \\    let _=value!(join!("b","c"),join!("bad"," key"));
            \\    let _=maybe!(join!("a","b"));
            \\    let _=maybe!(join!("b","c"),);
            \\}
            ;
        }
    };
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const syms = try a.create(tt.Symbols);
    try syms.init(a);
    defer syms.deinit();
    const c = try @import("../crate.zig").build(a, .{
        .symbols = syms,
        .id = @fromBackingInt(0),
        .name = "sample",
        .file = "src/lib.rs",
        .read = fixture.read,
        .edition = .rust2024,
        .env = &.{.{ .key = "ab", .value = "found" }},
    });
    try t.expectEqual(2, c.faults().len);
    try t.expectEqualStrings("found", c.faults()[0].text);
    try t.expectEqualStrings("bad key", c.faults()[1].text);
    try t.expectEqual(2, c.direct.count());
}

test "rust.builtin an included file finds its modules beside itself" {
    const Fixture = struct {
        fn read(_: A, path: Str) !Str {
            const rows = [_]struct { Str, Str }{
                .{
                    "src/lib.rs",
                    \\#[rustc_builtin_macro(include)] macro_rules! include {()=>{}}
                    \\macro_rules! indirect {()=>{ include!("gen/n.rs"); }}
                    \\mod proto { include!("gen/m.rs"); mod own; pub use self::one::One; }
                    \\mod q { indirect!{} }
                    \\include!("../data/all.rs");
                    \\fn f() { include!("gen/body.rs"); }
                    \\use proto::One; use proto::inner::two::Two; use q::three::Three; use q::four::Four; use a::A;
                },
                .{ "src/gen/m.rs", "pub mod one; pub mod inner { pub mod two; }" },
                .{ "src/gen/one.rs", "pub struct One;" },
                .{ "src/gen/inner/two.rs", "pub struct Two;" },
                .{ "src/proto/own.rs", "" },
                .{ "src/gen/n.rs", "pub mod three; #[path=\"x.rs\"] pub mod four;" },
                .{ "src/gen/three.rs", "pub struct Three;" },
                .{ "src/gen/x.rs", "pub struct Four;" },
                .{ "src/../data/all.rs", "#[path=\"macros/a.rs\"] mod a;" },
                .{ "src/../data/macros/a.rs", "pub struct A;" },
                .{ "src/gen/body.rs", "#[path=\"x.rs\"] mod local;" },
            };
            return for (rows) |row| {
                if (mem.eql(u8, path, row[0])) break row[1];
            } else error.FileNotFound;
        }
    };
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const syms = try a.create(tt.Symbols);
    try syms.init(a);
    defer syms.deinit();
    const c = try @import("../crate.zig").build(a, .{
        .symbols = syms,
        .id = @fromBackingInt(0),
        .name = "sample",
        .file = "src/lib.rs",
        .read = Fixture.read,
        .edition = .rust2024,
    });
    for (c.faults()) |f| std.debug.print("{t}: {s}\n", .{ f.code, f.text });
    try t.expectEqual(0, c.faults().len);
    // What it wrote has a place in it.
    var files: u32 = 0;
    for (c.sources(), 0..) |src, i| {
        if (src.from == .call) {
            if (c.texts.get(@fromBackingInt(@as(u32, @intCast(i))))) |x| {
                files += 1;
                const spot = (try c.find(.{ .buffer = @fromBackingInt(@as(u32, @intCast(i))), .node = .none }, 0)).?;
                try t.expectEqualStrings(x.file, spot.file);
                try t.expectEqualStrings(x.bytes.?, spot.text.bytes.?);
                try t.expect(!spot.expanded);
            }
        }
    }
    try t.expectEqual(4, files);
}

test "rust.builtin a generated call keeps the operand's edition" {
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const symbols = try a.create(tt.Symbols);
    try symbols.init(a);
    defer symbols.deinit();
    var c = try Crate.empty(a, symbols);
    for (comptime std.enums.values(ids.Edition)) |edition| {
        const v = try tt.lex(a, symbols, "consume(x)", edition);
        var b: Builder = .{ .c = &c, .v = v, .target = @fromBackingInt(1) };
        try b.one(.ident, try c.intern("wrapper"), 0);
        try b.one(.l_paren, .empty, 0);
        try b.operand(.{ .start = 0, .end = 4 });
        try b.one(.r_paren, .empty, 0);
        const result = try b.finish(4);
        const generated = if (edition == .blaze2027) ids.Edition.blaze else edition;
        for (result.tags, 0..) |_, i| {
            try t.expectEqual(if (i >= 2 and i < 6) edition else generated, result.editionAt(@intCast(i)));
        }
    }
}
