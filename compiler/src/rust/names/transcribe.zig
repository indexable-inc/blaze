//! Transcribe one matched arm. Indices select children of the capture tree,
//! lengths describe the template's loops, which can differ from the matcher.
const std = @import("std");
const ids = @import("../ids.zig");
const tt = @import("tt.zig");
const matching = @import("match.zig");
const token = @import("../syntax/tokens.zig");
const lexer = @import("../syntax/lexer.zig");
const Tag = token.Tag;
const Tokens = token.Tokens;
const A = std.mem.Allocator;
const Symbol = ids.Symbol;
const View = tt.View;
const heap = std.heap;
const mem = std.mem;
const parse = @import("../syntax/parse.zig").parse;
const Row = struct { tag: Tag, text: Symbol, origin: Tokens.Origin };
const Error = A.Error || error{
    InvalidTemplate,
    InconsistentRepetition,
    UnconstrainedRepetition,
    MetavariableStillRepeating,
    UnknownMetavariable,
    InvalidMetavariableDepth,
    UnknownMetavariableExpression,
    InvalidConcat,
    TranscriptionLimit,
};

pub fn run(
    keep: A,
    a: A,
    template: View,
    start: u32,
    end: u32,
    input: View,
    captures: matching.Captures,
    context: ids.Context,
) Error!Tokens {
    return marked(keep, keep, a, template, start, end, input, captures, .{
        .context = context,
        .crate_keyword = context,
        .dollar_crate = context,
    });
}

/// Of a token that a macro was given as `$x`: the `$x` that put it into the answer. rustc's `METAVAR_SPANS`. The first
/// one stays. rustc gives a tree that comes out of two of them the place of the second; here it keeps its own place.
pub const Variables = std.AutoHashMapUnmanaged(Written, Tokens.Origin);
pub const Written = struct { span: ids.Span, context: ids.Context };

const Marks = struct {
    context: ids.Context,
    crate_keyword: ids.Context,
    dollar_crate: ids.Context,
    /// Where a template with contexts of its own adds marks. Null: all its tokens get `context`.
    layers: ?struct {
        macro: ids.Def,
        to: *std.ArrayList(ids.Mark),
        /// A transparent macro's names are the caller's.
        transparent: bool,
        /// Null when no procedural macro can ask.
        variables: ?*Variables = null,
        /// Contexts are numbered per crate: the marks of the template's crate, when it is another.
        foreign: ?[]const ids.Mark,
    } = null,
};

/// The tokens live in `made` until a crate takes them. `a` is scratch.
pub fn marked(
    keep: A,
    made: A,
    a: A,
    template: View,
    start: u32,
    end: u32,
    input: View,
    captures: matching.Captures,
    marks: Marks,
) Error!Tokens {
    if (start > end or end >= template.tokens.tags.len) return error.InvalidTemplate;
    var state: State = .{
        .keep = keep,
        .a = a,
        .template = template,
        .input = input,
        .captures = captures,
        .marks = marks,
    };
    try state.emit(start, end, 0, 0);
    try state.append(.eof, .empty, try state.mark(end));
    return .{
        .tags = try made.dupe(Tag, state.rows.items(.tag)),
        .text = .{ .all = try made.dupe(Symbol, state.rows.items(.text)) },
        .origin = .{ .loose = try made.dupe(Tokens.Origin, state.rows.items(.origin)) },
        .edition = template.tokens.edition,
    };
}

const State = struct {
    /// Outlives the expansion, as `marks.layers.to` does.
    keep: A,
    a: A,
    template: View,
    input: View,
    captures: matching.Captures,
    marks: Marks,
    rows: std.MultiArrayList(Row) = .empty,
    indices: [128]u32 = undefined,
    lengths: [128]u32 = undefined,
    last_bound: ids.Context = .root,
    /// In `$($x)*`. rustc notes no tree that comes out of one.
    bare: bool = false,
    /// Written context to this expansion's.
    layered: std.AutoHashMapUnmanaged(ids.Context, ids.Context) = .empty,
    // Even an expansion made entirely of ignore expressions must terminate cheaply.
    fuel: usize = 8 << 20,

    fn charge(s: *State, cost: usize) Error!void {
        s.fuel = std.math.sub(usize, s.fuel, cost) catch return error.TranscriptionLimit;
    }

    fn append(s: *State, tag: Tag, text: Symbol, origin: Tokens.Origin) Error!void {
        try s.charge(1);
        try s.rows.append(s.a, .{ .tag = tag, .text = text, .origin = origin });
    }

    fn mark(s: *State, i: u32) Error!Tokens.Origin {
        var origin = s.template.origin(i);
        origin.context = try s.layer(origin.context);
        return origin;
    }

    fn layer(s: *State, written: ids.Context) Error!ids.Context {
        const l = s.marks.layers orelse return s.marks.context;
        if (written == .root or l.transparent) return s.marks.context;
        const slot = try s.layered.getOrPut(s.a, written);
        if (!slot.found_existing) {
            try l.to.append(s.keep, .{ .macro = l.macro, .written = if (l.foreign == null) written else .root });
            slot.value_ptr.* = @fromBackingInt(@as(u32, @intCast(l.to.items.len)));
        }
        return slot.value_ptr.*;
    }

    // A template written by another macro holds that macro's `$crate`, already
    // bound. It names the same crate however many expansions carry it.
    fn bound(s: *State, context: ids.Context) Error!ids.Context {
        const l = s.marks.layers orelse return context;
        const from = l.foreign orelse return context;
        const i = @backingInt(context) - 1;
        if (i >= from.len) return error.InvalidTemplate;
        const d = from[i].macro;
        if (s.last_bound != .root and l.to.items[@backingInt(s.last_bound) - 1].macro == d) return s.last_bound;
        try l.to.append(s.keep, .{ .macro = d });
        s.last_bound = @fromBackingInt(@as(u32, @intCast(l.to.items.len)));
        return s.last_bound;
    }

    fn literal(s: *State, i: u32) Error!void {
        var origin = try s.mark(i);
        if (s.template.tokens.tags[i] == .kw_crate) {
            const written = s.template.origin(i).context;
            origin.context = if (written == .root) s.marks.crate_keyword else try s.bound(written);
        }
        switch (s.template.tokens.tags[i]) {
            .l_paren, .r_paren, .l_brace, .r_brace, .l_bracket => {},
            // The space in `f "text"` changes the expression in a 2027 template.
            .ident => {
                const ts = s.template.tokens;
                if (ts.text.at(i) != @import("../symbols.zig").known("f") or
                    !@import("../edition.zig").enabled(.modes, origin.edition) or
                    i + 1 >= ts.tags.len or ts.tags[i + 1] != .str_lit) origin.spacing = .alone;
            },
            // rustc forgets it after a bracket too.
            else => origin.spacing = .alone,
        }
        try s.append(s.template.tokens.tags[i], s.template.tokens.text.at(i), origin);
    }

    fn intern(s: *State, bytes: []const u8) Error!Symbol {
        return try s.template.symbols.intern(bytes);
    }

    fn nameAt(s: *State, i: u32) Error!Symbol {
        if (!tt.ident(s.template.tokens.tags[i])) return error.InvalidTemplate;
        const name = s.template.tokens.text.at(i);
        if (name != .empty) return name;
        return s.intern(s.template.word(i));
    }

    fn emit(s: *State, first: u32, end: u32, depth: usize, enclosing_call: u32) Error!void {
        var call_end = enclosing_call;
        const tags = s.template.tokens.tags;
        try s.charge(end - first);
        var i = first;
        while (i < end) {
            if (tags[i] != .dollar or matching.terminalDollar(s.template, i, end)) {
                if (i >= call_end and
                    i > first and
                    tags[i - 1] == .bang and
                    (tags[i] == .l_paren or tags[i] == .l_bracket or tags[i] == .l_brace))
                {
                    call_end = s.template.mate(i);
                }
                try s.literal(i);
                i += 1;
                continue;
            }
            i += 1;
            switch (tags[i]) {
                .dollar => try s.literal(i),
                .kw_crate => {
                    var origin = try s.mark(i);
                    origin.context = s.marks.dollar_crate;
                    origin.dollar = true;
                    try s.append(.kw_crate, s.template.tokens.text.at(i), origin);
                },
                .l_brace => {
                    const close = s.template.mate(i);
                    if (close >= end) return error.InvalidTemplate;
                    try s.meta(i, close, depth);
                    i = close;
                },
                .l_paren => {
                    if (depth == s.indices.len) return error.TranscriptionLimit;
                    const close = s.template.mate(i);
                    if (close >= end or close + 1 >= end) return error.InvalidTemplate;
                    const sep = close + 1;
                    const op = switch (tags[sep]) {
                        .star, .plus, .question => sep,
                        else => sep + 1,
                    };
                    if (op >= end) return error.InvalidTemplate;
                    const n = try s.iterations(i + 1, close, depth);
                    switch (tags[op]) {
                        .plus => if (n == 0) return error.InconsistentRepetition,
                        .question => if (sep != op) return error.InconsistentRepetition,
                        .star => {},
                        else => return error.InvalidTemplate,
                    }
                    s.lengths[depth] = n;
                    const around = s.bare;
                    defer s.bare = around;
                    s.bare = sep == op and tags[op] != .question and close - i == 3 and tags[i + 1] == .dollar;
                    for (0..n) |k| {
                        if (k > 0 and sep != op) try s.literal(sep);
                        s.indices[depth] = @intCast(k);
                        try s.emit(i + 1, close, depth + 1, call_end);
                    }
                    i = op;
                },
                else => {
                    const name = try s.nameAt(i);
                    if (s.captures.get(name, s.indices[0..depth])) |value| {
                        switch (value) {
                            .fragment => |fragment| try s.splice(fragment, i, i < call_end),
                            .count => return error.MetavariableStillRepeating,
                        }
                    } else {
                        // Nested macro definitions can introduce fresh metavariables.
                        try s.literal(i - 1);
                        try s.literal(i);
                    }
                },
            }
            i += 1;
        }
    }

    fn note(s: *State, own: Tokens.Origin, variable: Tokens.Origin) Error!void {
        const known = (s.marks.layers orelse return).variables orelse return;
        const slot = try known.getOrPut(s.keep, .{ .span = own.span, .context = own.context });
        if (!slot.found_existing) slot.value_ptr.* = variable;
    }

    fn unwrappedRange(s: *const State, f: anytype) struct { u32, u32 } {
        const whole = .{ f.start, f.end };
        if (f.kind == .tt or f.tail != null or f.start >= f.end) return whole;
        if (s.input.tokens.tags[f.start] != .open_none or s.input.mate(f.start) != f.end - 1) return whole;
        return .{ f.start + 1, f.end - 1 };
    }

    fn splice(s: *State, f: anytype, i: u32, forwarded: bool) Error!void {
        // Macro arguments preserve nonterminals. In ordinary syntax only
        // precedence-sensitive fragments still require invisible parentheses.
        const grouping: enum { none, syntax, forward } = switch (f.kind) {
            .tt, .lifetime, .ident => .none,
            .expr, .expr_2021, .ty, .pat, .pat_param => .syntax,
            .vis, .stmt, .block, .path, .meta, .literal, .item => .forward,
        };
        const start, const end = s.unwrappedRange(f);
        // A tt capture can relay a nonterminal through arbitrarily many calls.
        // Only the final syntax consumer can discard its forwarding delimiters.
        // A statement keeps its group: no `;` has to follow it.
        const grouped = grouping == .syntax or (grouping == .forward and (forwarded or f.kind == .stmt));
        var marker = try s.mark(i);
        marker.wrap = if (f.kind == .stmt) .statement else if (grouping == .forward) .forward else .syntax;
        if (grouped) try s.append(.open_none, .empty, marker);
        const first = s.rows.len;
        // Of a tree in delimiters, those and not what is inside.
        if (start < end and (f.kind == .ident or f.kind == .lifetime or (f.kind == .tt and !s.bare))) {
            try s.note(s.input.origin(start), marker);
            if (end - start > 1) try s.note(s.input.origin(end - 1), marker);
        }
        var k = start;
        var opaque_until: u32 = 0;
        var enclosed: u32 = 0;
        while (k < end) : (k += 1) {
            const tags = s.input.tokens.tags;
            if (k >= opaque_until and
                k > start and
                tags[k - 1] == .bang and
                (tags[k] == .l_paren or tags[k] == .l_brace or tags[k] == .l_bracket))
            {
                opaque_until = s.input.mate(k);
            }
            if (!forwarded and
                k >= opaque_until and
                (tags[k] == .open_none or tags[k] == .close_none) and
                s.input.origin(k).wrap == .forward)
            {
                continue;
            }
            if (!forwarded and k >= opaque_until and f.kind != .tt and matching.literalGroup(s.input, k)) {
                try s.append(tags[k + 1], s.input.tokens.text.at(k + 1), s.input.origin(k + 1));
                k += 2;
                continue;
            }
            var origin = s.input.origin(k);
            if (k == start and (f.kind == .path or f.kind == .ident)) {
                origin.wrap = if (@backingInt(marker.edition) < @backingInt(ids.Edition.rust2021)) .bare else .syntax;
            }
            // Inside of delimiters `<` can compare.
            if ((f.kind == .path or f.kind == .ty) and k >= enclosed) switch (tags[k]) {
                .l_paren, .l_brace, .l_bracket => enclosed = s.input.mate(k),
                .lt, .shl => origin.arguments = origin.arguments or (k > start and tt.ident(tags[k - 1])),
                else => {},
            };
            try s.append(s.input.tokens.tags[k], s.input.tokens.text.at(k), origin);
        }
        if (f.tail) |part| {
            var origin = s.input.origin(end);
            const len = tt.spelling(part).len;
            const offset = if (f.kind == .tt) s.input.word(end).len - len else 0;
            origin.span = origin.span.within(.{ .offset = @intCast(offset), .len = @intCast(len) });
            if (f.kind == .tt) {
                if (!s.bare) try s.note(origin, marker);
            } else origin.joint = false;
            try s.append(part, .empty, origin);
        }
        if (f.kind != .tt and s.rows.len != first) {
            s.rows.items(.origin)[s.rows.len - 1].spacing = if (f.kind == .ident) .captured else .alone;
        }
        if (grouped) try s.append(.close_none, .empty, marker);
    }

    fn iterations(s: *State, first: u32, end: u32, depth: usize) Error!u32 {
        const tags = s.template.tokens.tags;
        var count: ?u32 = null;
        var i = first;
        while (i < end) : (i += 1) {
            if (tags[i] != .dollar or matching.terminalDollar(s.template, i, end)) continue;
            i += 1;
            if (!tt.ident(tags[i])) continue;
            const v = s.captures.get(try s.nameAt(i), s.indices[0..depth]) orelse continue;
            if (v == .count) {
                if (count != null and count.? != v.count) return error.InconsistentRepetition;
                count = v.count;
            }
        }
        return count orelse error.UnconstrainedRepetition;
    }

    fn number(s: *State, i: u32, n: u32) Error!void {
        var buf: [10]u8 = undefined;
        const bytes = std.fmt.bufPrint(&buf, "{d}", .{n}) catch unreachable;
        try s.append(.int_lit, try s.intern(bytes), try s.mark(i));
    }

    fn level(s: *State, first: u32, end: u32) Error!u32 {
        if (first == end) return 0;
        if (end - first != 1) return error.InvalidMetavariableDepth;
        const tag = s.template.tokens.tags[first];
        if (tag != .int_lit and tag != .float_lit) return error.InvalidMetavariableDepth;
        return @import("../syntax/scale.zig").unsigned(u32, s.template.word(first), 10) catch
            error.InvalidMetavariableDepth;
    }

    fn meta(s: *State, open: u32, close: u32, depth: usize) Error!void {
        const tags = s.template.tokens.tags;
        if (close - open < 4 or tags[open + 2] != .l_paren or s.template.mate(open + 2) != close - 1) {
            return error.InvalidTemplate;
        }
        const first = open + 3;
        const end = close - 1;
        const Op = enum { index, len, count, ignore, concat };
        const op = std.meta.stringToEnum(Op, s.template.word(open + 1)) orelse
            return error.UnknownMetavariableExpression;
        switch (op) {
            .index, .len => {
                const up = try s.level(first, end);
                if (up >= depth) return error.InvalidMetavariableDepth;
                const k = depth - up - 1;
                try s.number(open, if (op == .index) s.indices[k] else s.lengths[k]);
            },
            .count, .ignore => {
                if (end - first < 2 or tags[first] != .dollar) return error.InvalidTemplate;
                const name = try s.nameAt(first + 1);
                const layers = s.captures.depth(name) orelse return error.UnknownMetavariable;
                if (op == .ignore) {
                    if (end - first != 2) return error.InvalidTemplate;
                    return;
                }
                const up = if (first + 2 == end) 0 else blk: {
                    if (tags[first + 2] != .comma or first + 3 == end) return error.InvalidTemplate;
                    break :blk try s.level(first + 3, end);
                };
                if (up >= layers or layers - up <= depth) return error.InvalidMetavariableDepth;
                try s.number(open, try s.sum(name, depth, layers - up));
            },
            .concat => try s.concat(open, first, end, depth),
        }
    }

    fn sum(s: *State, name: Symbol, depth: usize, target: usize) Error!u32 {
        if (depth >= s.indices.len) return error.TranscriptionLimit;
        const v = s.captures.get(name, s.indices[0..depth]) orelse return error.UnknownMetavariable;
        if (v != .count) return error.InvalidMetavariableDepth;
        if (depth + 1 == target) return v.count;
        try s.charge(v.count);
        var total: u32 = 0;
        for (0..v.count) |k| {
            s.indices[depth] = @intCast(k);
            total = std.math.add(u32, total, try s.sum(name, depth + 1, target)) catch return error.TranscriptionLimit;
        }
        return total;
    }

    fn concat(s: *State, open: u32, first: u32, end: u32, depth: usize) Error!void {
        var bytes: std.ArrayList(u8) = .empty;
        defer bytes.deinit(s.a);
        var i = first;
        var parts: usize = 0;
        while (i < end) {
            var view = s.template;
            var at = i;
            if (view.tokens.tags[i] == .dollar) {
                i += 1;
                if (i == end) return error.InvalidConcat;
                const value = s.captures.get(try s.nameAt(i), s.indices[0..depth]) orelse
                    return error.UnknownMetavariable;
                if (value != .fragment) return error.InvalidConcat;
                const f = value.fragment;
                if (f.tail != null or f.end - f.start != 1) return error.InvalidConcat;
                switch (f.kind) {
                    .ident, .literal, .tt => at = f.start,
                    else => return error.InvalidConcat,
                }
                view = s.input;
            }
            const tag = view.tokens.tags[at];
            const part = view.word(at);
            try s.charge(part.len);
            if (tag == .str_lit or tag == .raw_str_lit) {
                const raw = lexer.unescapeStringLit(
                    s.a,
                    part,
                    @fromBackingInt(@backingInt(tag)),
                ) catch |err| switch (err) {
                    error.OutOfMemory => return error.OutOfMemory,
                    else => return error.InvalidConcat,
                };
                defer s.a.free(raw);
                try bytes.appendSlice(s.a, raw);
            } else if (tt.ident(tag) or tag == .int_lit) {
                try bytes.appendSlice(s.a, part);
            } else return error.InvalidConcat;
            parts += 1;
            i += 1;
            if (i == end) break;
            if (s.template.tokens.tags[i] != .comma) return error.InvalidConcat;
            i += 1;
        }
        if (parts < 2 or mem.eql(u8, bytes.items, "_")) return error.InvalidConcat;
        var lexed = try lexer.lex(s.a, bytes.items);
        defer lexed.deinit(s.a);
        if (lexed.tokens.len != 2 or lexed.tokens.items(.len)[0] != bytes.items.len) return error.InvalidConcat;
        const tag: Tag = @fromBackingInt(@backingInt(lexed.tokens.items(.tag)[0]));
        if (!tt.ident(tag) or tag == .raw_ident) return error.InvalidConcat;
        try s.append(tag, try s.intern(bytes.items), try s.mark(open));
    }
};

test "rust.names transcribe nested repetition, counts, identifier construction and contexts" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const symbols = try a.create(tt.Symbols);
    try symbols.init(a);
    defer symbols.deinit();

    const p = try tt.lex(a, symbols, "$(($($x:ident),*))*", .rust2021);
    const input = try tt.lex(a, symbols, "(a,b)()(c)()", .rust2018);
    const captures = (try matching.run(
        a,
        p,
        0,
        @intCast(p.tokens.tags.len - 1),
        input,
        0,
        @intCast(input.tokens.tags.len - 1),
        null,
    )).?;
    const cases = [_]struct { []const u8, []const u8 }{
        .{ "${count($x)} ${count($x, 1)}", "3 4" },
        .{ "$([${count($x)} $($x),*]);*", "[2 a,b];[0];[1 c];[0]" },
        .{ "$($(${ignore($x)} ${index(1)} ${index()} ${len()} ${len(1)})*)*", "0 0 2 4 0 1 2 4 2 0 1 4" },
        .{ "$($(${concat(\"ab\", $x, 42)})*)*", "aba42 abb42 abc42" },
        .{ "$crate $$ $fresh", "crate $ $fresh" },
    };
    const context: ids.Context = @fromBackingInt(9);
    for (cases) |case| {
        const template = try tt.lex(a, symbols, case[0], .rust2021);
        const got = try run(a, a, template, 0, @intCast(template.tokens.tags.len - 1), input, captures, context);
        const want = try tt.lex(a, symbols, case[1], .rust2021);
        try t.expectEqualSlices(Tag, want.tokens.tags, got.tags);
        try t.expectEqualSlices(Symbol, want.tokens.text.all, got.text.all);
        for (got.text.all, got.tags, 0..) |text, tag, i| {
            const origin = got.origin.at(i);
            const spliced = tag == .ident and symbols.get(text).len == 1;
            try t.expectEqual(if (spliced) ids.Context.root else context, origin.context);
            try t.expectEqual(if (spliced) ids.Edition.rust2018 else ids.Edition.rust2021, origin.edition);
        }
    }
    for ([_]ids.Edition{ .rust2024, .blaze, .blaze2027 }) |ed| {
        const template = try tt.lex(a, symbols, "f\"x\" f \"y\"", ed);
        const got = try run(a, a, template, 0, 4, input, captures, context);
        try t.expectEqual(ed == .blaze2027, got.origin.at(0).spacing == .joined);
        try t.expectEqual(Tokens.Spacing.alone, got.origin.at(2).spacing);
    }
    const bad = try tt.lex(a, symbols, "$($x)*", .rust2021);
    try t.expectError(
        error.MetavariableStillRepeating,
        run(a, a, bad, 0, @intCast(bad.tokens.tags.len - 1), input, captures, context),
    );
}

test "rust.names a captured path or name keeps that a macro from before 2021 puts it" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const symbols = try a.create(tt.Symbols);
    try symbols.init(a);
    defer symbols.deinit();
    const input = try tt.lex(a, symbols, "a::B", .rust2021);
    const name = try tt.lex(a, symbols, "B", .rust2021);
    // What rustc 1.101 takes for `&$x` of each kind, where the macro's crate is of the edition and `B` is a trait.
    inline for (.{
        .{ "$x:path", .rust2018, true },  .{ "$x:path", .rust2015, true },   .{ "$x:path", .rust2021, false },
        .{ "$x:ident", .rust2018, true }, .{ "$x:ident", .rust2024, false }, .{ "$x:ty", .rust2018, false },
        .{ "$x:tt", .rust2018, false },
    }) |case| {
        const given = if (comptime mem.endsWith(u8, case[0], "path") or mem.endsWith(u8, case[0], "ty"))
            input
        else
            name;
        const pattern = try tt.lex(a, symbols, case[0], case[1]);
        const captures = (try matching.run(
            a,
            pattern,
            0,
            @intCast(pattern.tokens.tags.len - 1),
            given,
            0,
            @intCast(given.tokens.tags.len - 1),
            parse,
        )).?;
        const template = try tt.lex(a, symbols, "& $x", case[1]);
        const got = try run(
            a,
            a,
            template,
            0,
            @intCast(template.tokens.tags.len - 1),
            given,
            captures,
            @fromBackingInt(9),
        );
        const at = mem.indexOfScalar(Tag, got.tags, .ident).?;
        try t.expectEqual(case[2], got.origin.at(at).wrap == .bare);
        for (0..got.tags.len) |i| if (i != at) try t.expect(got.origin.at(i).wrap != .bare);
    }
}

test "rust.names forward nonterminals and desugar documentation before matching" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const symbols = try a.create(tt.Symbols);
    try symbols.init(a);
    defer symbols.deinit();

    const pattern = try tt.lex(a, symbols, "$( #[$m:meta] )* $v:vis fn $n:ident() $b:block $( $t:ty )*", .rust2021);
    const matcher = try matching.compile(a, a, pattern, 0, @intCast(pattern.tokens.tags.len - 1));
    const forward = try tt.lex(a, symbols, "again! { $(#[$m])* $v fn $n() $b $($t)* }", .rust2021);
    const output = try tt.lex(a, symbols, "$(#[$m])* $v fn $n() $b", .rust2021);
    const relay = try tt.lex(a, symbols, "again! { $(#[$m])* $v fn $n() $b }", .rust2021);
    const item = try tt.lex(a, symbols, "$i:item", .rust2021);
    const whole = try matching.compile(a, a, item, 0, @intCast(item.tokens.tags.len - 1));
    const trees = try tt.lex(a, symbols, "$($x:tt)*", .rust2021);
    const pass = try matching.compile(a, a, trees, 0, @intCast(trees.tokens.tags.len - 1));
    const emit = try tt.lex(a, symbols, "$($x)*", .rust2021);
    for ([_][]const u8{ "/// xyz\npub fn f() {} u8 i8", "#[allow(dead_code)] fn g() {}", "fn h() {}" }) |source| {
        const raw = try tt.lex(a, symbols, source, .rust2021);
        const input = try tt.macroInput(a, raw, 0, @intCast(raw.tokens.tags.len - 1), .raw);
        const first = (try matcher.match(a, input.view, input.start, input.end, parse)).?;
        const nested = try run(
            a,
            a,
            forward,
            0,
            @intCast(forward.tokens.tags.len - 1),
            input.view,
            first,
            @fromBackingInt(1),
        );
        const view = try tt.index(a, symbols, nested, @fromBackingInt(1));
        const second = (try matcher.match(a, view, 3, view.mate(2), parse)).?;
        const result = try run(a, a, output, 0, @intCast(output.tokens.tags.len - 1), view, second, @fromBackingInt(2));
        const parsed = try parse(a, &result, .items, 0);
        try t.expectEqual(0, parsed.tree.faults().len);
        try t.expectEqual(1, parsed.tree.as(.root, .none).items.len);
        const wrapped = try run(
            a,
            a,
            relay,
            0,
            @intCast(relay.tokens.tags.len - 1),
            input.view,
            first,
            @fromBackingInt(1),
        );
        const args = try tt.index(a, symbols, wrapped, @fromBackingInt(1));
        try t.expect((try whole.match(a, args, 3, args.mate(2), parse)) != null);
        const captured = (try pass.match(a, args, 3, args.mate(2), parse)).?;
        const relayed = try run(a, a, emit, 0, @intCast(emit.tokens.tags.len - 1), args, captured, @fromBackingInt(2));
        try t.expectEqualSlices(Tag, result.tags, relayed.tags);
    }
}

test "rust.names macro_rules parameters use the writer's edition across crates" {
    const front = @import("crate.zig");
    const tree = @import("../syntax/tree.zig");
    const fixture = struct {
        fn read(_: A, file: []const u8) ![]const u8 {
            if (mem.eql(u8, file, "m")) return
            \\pub mod pre { pub mod rust_2024 {} }
            \\#[prelude_import] use crate::pre::rust_2024::*;
            \\#[macro_export] macro_rules! both {
            \\    ($($input:tt)*) => { pub fn template(mut x:u8) {} $($input)* }
            \\}
            ;
            return "std::both!{ pub fn argument(mut y:u8) {} }";
        }
    };
    const t = std.testing;
    for ([_]ids.Edition{ .rust2024, .blaze }) |provider| {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const syms = try a.create(tt.Symbols);
        try syms.init(a);
        defer syms.deinit();
        const caller = ids.Edition.blaze2027;
        const m = try a.create(front.Crate);
        m.* = try front.build(a, .{
            .symbols = syms,
            .id = @fromBackingInt(0),
            .name = "std",
            .file = "m",
            .read = fixture.read,
            .edition = provider,
        });
        try t.expectEqual(0, m.faults().len);
        const c = try front.build(a, .{
            .symbols = syms,
            .id = @fromBackingInt(1),
            .name = "c",
            .file = "c",
            .read = fixture.read,
            .edition = caller,
            .libraries = &.{m},
        });
        try t.expectEqual(0, c.faults().len);
        for ([_][]const u8{ "template", "argument" }, [_]ids.Edition{ provider, caller }) |name, edition| {
            const d = (c.lookup(c.table.root, .values, try c.intern(name)) orelse return error.MissingFunction).def;
            const p = c.column(d, .place);
            const tr = c.ast(p.buffer);
            const param = tr.list(tr.as(.item_fn, p.node).params)[0];
            try t.expectEqual(edition, c.view(p.buffer).tokens.editionAt(@backingInt(tr.token(param))));
            try t.expectEqual(
                if (edition == .blaze2027) tree.Mode.change else tree.Mode.rust,
                tr.as(.param, param).mode,
            );
        }
    }
}

test "rust.names concat refuses a type even when it ends inside a token" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const symbols = try a.create(tt.Symbols);
    try symbols.init(a);
    defer symbols.deinit();
    const pattern = try tt.lex(a, symbols, "$t:ty = $e:expr", .rust2021);
    const matcher = try matching.compile(a, a, pattern, 0, @intCast(pattern.tokens.tags.len - 1));
    const template = try tt.lex(a, symbols, "${concat(A,$t)}", .rust2021);
    const end: u32 = @intCast(template.tokens.tags.len - 1);
    for ([_][]const u8{ "u8+=0", "u8+ =0", "u8=0" }) |src| {
        const input = try tt.lex(a, symbols, src, .rust2021);
        const last: u32 = @intCast(input.tokens.tags.len - 1);
        const captures = (try matcher.match(a, input, 0, last, parse)).?;
        try t.expectError(error.InvalidConcat, run(a, a, template, 0, end, input, captures, @fromBackingInt(1)));
    }
}

test "rust.names split captures point at the source of each part" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const symbols = try a.create(tt.Symbols);
    try symbols.init(a);
    defer symbols.deinit();
    const src =
        \\macro_rules! sink { ($($x:tt)*) => {} }
        \\macro_rules! rest { ($($n:tt : $t:ty)*) => { sink!{$($n $t)*} } }
        \\rest!(é: u8+=:Vec<Vec<u8>>=:u8);
    ;
    const c = try @import("crate.zig").build(a, .{
        .symbols = symbols,
        .id = @fromBackingInt(0),
        .name = "example",
        .file = src,
        .read = @import("proc.zig").Fake.read,
        .edition = .rust2021,
    });
    try t.expectEqual(0, c.faults().len);
    const plus = mem.find(u8, src, "+=").?;
    const angles = mem.find(u8, src, ">>=").?;
    const file = c.view(@fromBackingInt(0));
    const name = for (0..file.tokens.tags.len) |i| {
        if (mem.eql(u8, file.word(@intCast(i)), "é")) break i;
    } else return error.MissingName;
    const offsets = [_]usize{ plus, plus + 1, angles, angles + 2 };
    var seen: usize = 0;
    for (c.sources(), 0..) |source, buffer| {
        if (source.from != .call) continue;
        const id: ids.Buffer = @fromBackingInt(@as(u32, @intCast(buffer)));
        for (source.tokens.tags, 0..) |tag, at| {
            if (tag != .plus and tag != .eq and tag != .shr) continue;
            const spot = try c.find(.{ .buffer = id, .node = .none }, @intCast(at)) orelse return error.MissingLocation;
            try t.expect(seen < offsets.len);
            try t.expectEqual(offsets[seen], spot.offset);
            const view = c.view(id);
            try t.expectEqualStrings(view.word(@intCast(at)), src[spot.offset..][0..spot.len]);
            const sent = try c.findSpan(view.origin(@intCast(at)).span) orelse return error.MissingLocation;
            try t.expectEqual(spot.offset, sent.offset);
            try t.expectEqual(spot.len, sent.len);
            var synthetic = view.origin(@intCast(at)).span;
            synthetic.token = @intCast(name);
            const whole = try c.findSpan(synthetic) orelse return error.MissingLocation;
            try t.expectEqualStrings("é", src[whole.offset..][0..whole.len]);
            seen += 1;
        }
    }
    try t.expectEqual(offsets.len, seen);
}

test "rust.names a capture that ends inside of a token prints as rustc prints it" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const symbols = try a.create(tt.Symbols);
    try symbols.init(a);
    defer symbols.deinit();
    const one = .{ "$t:ty = $e:expr", "$t" };
    const many = .{ "$($n:tt : $t:ty)*", "$($n$t)*" };
    inline for (.{
        .{ one, "dyn Send+=1", "dyn Send+" },
        .{ one, "dyn Send+=-1", "dyn Send+" },
        .{ one, "dyn Send + = 1", "dyn Send +" },
        .{ one, "Vec<u8>=1", "Vec<u8>" },
        .{ one, "Vec<Vec<u8>>= 1", "Vec<Vec<u8>>" },
        .{ many, "x : Vec<u8>=:u8", "x Vec<u8> =u8" },
        .{ many, "x : dyn Send+=:u8", "x dyn Send+ =u8" },
        .{ many, "x : Vec<Vec<u8>>= : u8", "x Vec<Vec<u8>> = u8" },
        .{ many, "x : u8 =:u8", "x u8 =u8" },
    }) |case| {
        const pattern = try tt.lex(a, symbols, case[0][0], .rust2021);
        const input = try tt.lex(a, symbols, case[1], .rust2021);
        const captures = (try matching.run(
            a,
            pattern,
            0,
            @intCast(pattern.tokens.tags.len - 1),
            input,
            0,
            @intCast(input.tokens.tags.len - 1),
            parse,
        )).?;
        const template = try tt.lex(a, symbols, case[0][1], .rust2021);
        const end: u32 = @intCast(template.tokens.tags.len - 1);
        var variables: Variables = .empty;
        var marks: std.ArrayList(ids.Mark) = .empty;
        const context: ids.Context = @fromBackingInt(1);
        const out = try marked(a, a, a, template, 0, end, input, captures, .{
            .context = context,
            .crate_keyword = context,
            .dollar_crate = context,
            .layers = .{ .macro = .none, .to = &marks, .transparent = false, .variables = &variables, .foreign = null },
        });
        const view = try tt.index(a, symbols, out, @fromBackingInt(1));
        const text = try @import("builtin.zig").stringify(a, view, 0, @intCast(out.tags.len - 1));
        try t.expectEqualStrings(case[2], text);
        if (mem.indexOfScalar(Tag, out.tags, .plus)) |at| {
            const joint = mem.endsWith(u8, case[1], "=-1") or mem.endsWith(u8, case[1], "=:u8");
            try t.expectEqual(joint, out.origin.at(at).joint);
        }
        if (mem.indexOfScalar(Tag, out.tags, .eq)) |at| {
            const eq = out.origin.at(at);
            try t.expectEqual(mem.endsWith(u8, case[2], "=u8"), eq.joint);
            try t.expect(variables.contains(.{ .span = eq.span, .context = eq.context }));
        }
    }
}
