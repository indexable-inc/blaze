//! Calls of procedural macros. Resolution collects every call that is ready,
//! hands them over as one batch, and reads the answers like any other expansion.
//! Who answers is an argument: this file never runs a macro.
const std = @import("std");
const ids = @import("../ids.zig");
const tree = @import("../syntax/tree.zig");
const tt = @import("tt.zig");
const defs = @import("defs.zig");
const Tokens = @import("../syntax/tokens.zig").Tokens;
const Tag = @import("../syntax/tokens.zig").Tag;
const Crate = @import("crate.zig").Crate;
const known = @import("../symbols.zig").known;
const Def = ids.Def;
const Place = defs.Place;
const Symbol = ids.Symbol;
const Str = []const u8;
const A = std.mem.Allocator;
const Map = @import("../map.zig").Map;
const fmt = std.fmt;
const mem = std.mem;
const meta = std.meta;

/// What `proc_macro`, `proc_macro_attribute` and `proc_macro_derive(name, attributes(helpers))` say.
pub const Macro = union(enum) {
    function,
    attribute,
    derive: struct { name: Symbol, helpers: []const Symbol },
};
pub const Kind = meta.Tag(Macro);

/// Tokens `first..last` of `view`.
pub const Input = struct { view: tt.View, first: u32, last: u32 };

pub const Call = struct {
    /// The function that is the macro.
    macro: Def,
    kind: Kind,
    /// The call or the attribute.
    at: Place,
    /// Of the token that names the macro: `Span::call_site()`.
    site: Tokens.Origin,
    /// The context to put back where `site` has one of its own; see `helperSite`.
    outer: ?ids.Context = null,
    /// What `Span::mixed_site()` marks: this call alone.
    context: ids.Context,
    input: Input,
    /// Between the delimiters of an attribute, or after its `=`.
    args: ?Input = null,
};

pub const Answer = union(enum) {
    tokens: Tokens,
    /// The macro itself gave up. The program is wrong.
    panicked: Str,
    /// The macro emitted this error.
    reported: Str,
    /// Blaze could not run it.
    gap: Str,
};

pub const Expander = struct {
    context: *anyopaque,
    /// Answers every call. An error ends the build of the crate.
    run: *const fn (*anyopaque, *Crate, []const Call, []Answer) anyerror!void,
};

const Candidate = struct { place: Place, at: Place, name: Str };
const Helper = struct { item: Def, name: Symbol };
const Given = struct { by: Place, name: Symbol };
pub const State = struct {
    refused: Map(ids.Span, void) = .empty,
    refused_attrs: Map(Place, void) = .empty,
    refused_proc: bool = false,
    /// Attributes that the derives of an item claim for the item and its parts.
    helpers: Map(Helper, void) = .empty,
    /// Attributes that the derives in front of an attribute macro claim in all it answers.
    given: Map(Given, void) = .empty,
    /// Attributes nothing defines, until the derives of their item are known.
    candidates: std.ArrayList(Candidate) = .empty,
    variables: @import("transcribe.zig").Variables = .empty,
};

pub fn of(c: *const Crate, d: Def, kind: Kind) bool {
    const macro = c.home(d).metadata.items[d.index].procedural orelse return false;
    return macro == kind;
}

pub fn claim(c: *Crate, item: Def, names: []const Symbol) !void {
    for (names) |name| try c.macros.helpers.put(c.work, .{ .item = item, .name = name }, {});
}

/// What the derives before the attribute `by` claim holds in the answer of its macro.
pub fn give(c: *Crate, by: Place, names: []const Symbol) !void {
    for (names) |name| try c.macros.given.put(c.work, .{ .by = by, .name = name }, {});
}

/// The helper attributes of `macro`. Null if it is no derive that this build can run.
pub fn helpersOf(c: *const Crate, macro: Def) ?[]const Symbol {
    if (c.outside_body_key.expander == null or !of(c, macro, .derive)) return null;
    return c.home(macro).metadata.items[macro.index].procedural.?.derive.helpers;
}

/// Whether a derive on the item around `place` claims the attribute `name`.
pub fn claimed(c: *const Crate, place: Place, name: Symbol) bool {
    if (c.macros.given.count() != 0) {
        var buffer = place.buffer;
        while (c.sources()[@backingInt(buffer)].from == .call) {
            const by = c.sources()[@backingInt(buffer)].from.call;
            if (c.macros.given.contains(.{ .by = by, .name = name })) return true;
            buffer = by.buffer;
        }
    }
    if (c.macros.helpers.count() == 0) return false;
    var d = c.owners.get(place) orelse return false;
    while (d != Def.none) : (d = c.column(d, .parent)) switch (c.column(d, .kind)) {
        .struct_, .enum_, .union_ => return c.macros.helpers.contains(.{ .item = d, .name = name }),
        .field, .variant, .constructor, .param_type, .param_const, .param_lifetime => {},
        else => return false,
    };
    return false;
}

pub fn candidate(c: *Crate, place: Place, at: Place, name: Str) !void {
    try c.macros.candidates.append(c.work, .{ .place = place, .at = at, .name = name });
}

pub fn judge(c: *Crate) !void {
    for (c.macros.candidates.items) |x| {
        if (!claimed(c, x.place, try c.intern(x.name))) try c.fault(x.at, .gap, x.name);
    }
    c.macros.candidates.clearRetainingCapacity();
}

/// One call has one mark, however many tokens of its answer carry it.
pub fn mark(c: *Crate, macro: Def) !ids.Context {
    if (c.contexts.items.len >= std.math.maxInt(u32)) return error.TooManyContexts;
    try c.contexts.append(c.a, .{ .macro = macro });
    return @fromBackingInt(@as(u32, @intCast(c.contexts.items.len)));
}

/// `#[macro_export(local_inner_macros)]` reads each `name!` of its template as `$crate::name!`.
/// What a procedural macro writes at its call site there is not of that template, so in such a
/// template the call site has a mark of its own until `accept` has seen the answer.
fn helperSite(c: *Crate, call: *Call) !void {
    const by = @import("builtin/scope.zig").definition(c, call.site.context) orelse return;
    if (!c.home(by).metadata.items[by.index].local_inner_macros) return;
    call.outer = call.site.context;
    call.site.context = try mark(c, call.macro);
}

/// Only the names of macro calls keep the mark: every other name means what it means at the call.
fn outerSite(c: *Crate, call: Call, tokens: Tokens) !Tokens {
    const outer = call.outer orelse return tokens;
    const new = try c.work.alloc(Tokens.Origin, tokens.origin.len() orelse return tokens);
    for (new, 0..) |*x, i| {
        x.* = tokens.origin.at(i);
        if (x.context != call.site.context) continue;
        const helper = tokens.tags[i] == .ident and i + 1 < new.len and tokens.tags[i + 1] == .bang;
        if (!helper) x.context = outer;
    }
    var out = tokens;
    out.origin = .{ .loose = new };
    return out;
}

pub fn function(c: *Crate, macro: Def, at: Place, args: tree.Range) !Call {
    return called(
        c,
        macro,
        at,
        c.view(at.buffer),
        @backingInt(c.ast(at.buffer).token(at.node)),
        @backingInt(args.start),
        @backingInt(args.end),
    );
}

fn called(c: *Crate, macro: Def, at: Place, v: tt.View, name: u32, start: u32, end: u32) !Call {
    const input = try tt.macroInput(c.work, v, start, end, .str);
    var call: Call = .{
        .macro = macro,
        .kind = .function,
        .at = at,
        .site = v.origin(name),
        .context = try mark(c, macro),
        .input = .{ .view = input.view, .first = input.start, .last = input.end },
    };
    try helperSite(c, &call);
    return call;
}

/// The call of the attribute `at` on an item. Its `cfg`s hold, and `places` are its attributes
/// with every `cfg_attr` replaced by what it gave. The derives before `at` have had their turn.
pub fn attribute(c: *Crate, macro: Def, item: Place, at: Place, places: []const Place) !Call {
    const t = c.ast(item.buffer);
    const list: tree.List = switch (t.get(item.node)) {
        inline else => |x| if (@hasField(@TypeOf(x), "attrs")) x.attrs else return error.MacroInputItem,
    };
    var w: Writer = .{ .c = c, .t = t, .v = c.view(item.buffer), .buffer = item.buffer };
    var outer = list;
    while (outer.len != 0 and inside(t, t.list(outer)[outer.len - 1])) outer.len -= 1;
    const head = try w.region(outer) orelse return error.MacroInputItem;
    const end = try extent(c, w.v, head.first);
    const x = t.as(.attr, at.node);
    const v = w.v;
    var first = @backingInt(x.args.start);
    var last = @backingInt(x.args.end);
    if (first != last) {
        first += 1;
        if (v.tokens.tags[first - 1] != .eq) last -= 1;
    }
    const rules = !of(c, macro, .attribute);
    if (rules) {
        try w.paren(.l_paren, first);
        try w.copy(first, last);
        try w.paren(.r_paren, last);
        try w.paren(.l_paren, head.last);
    }
    var before = true;
    for (places) |own| {
        if (meta.eql(own, at)) before = false;
        if (meta.eql(own, at) or inside(t, own.node) or word(c, own) == known("cfg") or (before and expanded(c, own))) {
            continue;
        }
        try w.attribute(own.node);
    }
    w.at = head.last;
    try w.upto(end);
    if (rules) try w.paren(.r_paren, end);
    const args = try tt.macroInput(c.work, v, first, last, .str);
    return .{
        .macro = macro,
        .kind = .attribute,
        .at = at,
        .site = v.origin(@backingInt(t.token(x.path))),
        .context = try mark(c, macro),
        .input = try w.finish(end),
        .args = if (rules) null else .{ .view = args.view, .first = args.start, .last = args.end },
    };
}

/// `#![..]` stands in the item, behind its name.
fn inside(t: *const tree.Tree, n: tree.Index) bool {
    return switch (t.get(n)) {
        inline .attr, .doc => |x| x.inner == .inner,
        else => false,
    };
}

/// A call whose answer is wanted now, from a body.
pub fn single(c: *Crate, x: Expander, macro: Def, at: Place, args: tree.Range) !?Tokens {
    return one(c, x, try function(c, macro, at, args));
}

/// A call in the input of the builtin at `at`. `name` is the first token of the call's path in `v`.
pub fn nested(c: *Crate, x: Expander, macro: Def, at: Place, v: tt.View, name: u32, start: u32, end: u32) !?Tokens {
    return one(c, x, try called(c, macro, at, v, name, start, end));
}

fn one(c: *Crate, x: Expander, call: Call) !?Tokens {
    var answer: [1]Answer = undefined;
    try x.run(x.context, c, &.{call}, &answer);
    return accept(c, call, answer[0]);
}

pub fn accept(c: *Crate, call: Call, answer: Answer) !?Tokens {
    // People know a derive by the name they write, not by its function.
    const macro = c.home(call.macro).metadata.items[call.macro.index].procedural orelse return error.MissingMacro;
    const name = c.text(if (macro == .derive) macro.derive.name else c.column(call.macro, .name));
    switch (answer) {
        .tokens => |tokens| return try outerSite(c, call, tokens),
        .panicked => |why| try c.fault(
            call.at,
            .compile_error,
            try fmt.allocPrint(c.a, "{s} panicked: {s}", .{ name, why }),
        ),
        .reported => |why| try c.fault(call.at, .compile_error, try fmt.allocPrint(c.a, "{s}: {s}", .{ name, why })),
        .gap => |why| try c.fault(call.at, .gap, try fmt.allocPrint(c.a, "{s}: {s}", .{ name, why })),
    }
    return null;
}

/// What a derive at `at` receives: the item with its `cfg`s decided, without
/// that attribute and the expanded ones before it. A `cfg` inside an expression
/// or a type goes along as written, and is decided where it is put.
pub fn deriveInput(c: *Crate, item: Def, at: Place) !Input {
    const place = c.column(item, .place);
    const t = c.ast(place.buffer);
    var w: Writer = .{ .c = c, .t = t, .v = c.view(place.buffer), .buffer = place.buffer };
    const x: struct { attrs: tree.List, generics: tree.Index, parts: tree.List } = switch (t.get(place.node)) {
        inline .item_struct, .item_union => |y| .{
            .attrs = y.attrs,
            .generics = y.generics,
            .parts = fields(t, y.data),
        },
        .item_enum => |y| .{ .attrs = y.attrs, .generics = y.generics, .parts = y.variants },
        else => return error.InvalidDeriveTarget,
    };
    const head = try w.region(x.attrs) orelse return error.InvalidDeriveTarget;
    const end = try extent(c, w.v, head.first);
    w.at = head.first;
    var before = true;
    for (c.attrs(item)) |own| {
        if (meta.eql(own, at)) {
            before = false;
            continue;
        }
        if (before and expanded(c, own)) continue;
        try w.attribute(own.node);
    }
    if (before) return error.InvalidDeriveTarget;
    w.at = head.last;
    if (x.generics != .none) try w.parts(t.as(.generics, x.generics).params, false);
    try w.parts(x.parts, true);
    try w.upto(end);
    return w.finish(end);
}

pub fn fields(t: *const tree.Tree, data: tree.Index) tree.List {
    return switch (t.get(data)) {
        inline .data_record, .data_tuple => |x| x.fields,
        else => .{},
    };
}

/// Expansion has used these up by the time a later attribute runs.
fn expanded(c: *const Crate, at: Place) bool {
    if (c.builtins.attributes.derives.contains(at)) return true;
    const name = word(c, at) orelse return false;
    return name == known("cfg") or name == known("derive") or name == known("derive_const");
}

fn clause(t: *const tree.Tree, n: tree.Index) bool {
    return t.tag(n) == .clause or t.tag(n) == .condition;
}

/// The path of an attribute, if that is one word.
fn word(c: *const Crate, at: Place) ?Symbol {
    const t = c.ast(at.buffer);
    if (t.tag(at.node) != .attr) return null;
    const path = t.as(.path, t.as(.attr, at.node).path);
    if (path.global == .yes or path.segments.len != 1) return null;
    return c.symbol(at, t.token(t.list(path.segments)[0]));
}

/// The token after the item that starts, with its attributes, at `first`.
fn extent(c: *Crate, v: tt.View, first: u32) !u32 {
    const keep = c.scratch.mark();
    defer c.scratch.rewind(keep);
    const parsed = try @import("../syntax/parse.zig").parse(c.scratch.allocator(), &v.tokens, .item, first);
    if (parsed.node == .none or parsed.remainder != null) return error.MacroInputItem;
    return parsed.end;
}

const Bounds = struct { first: u32, last: u32 };
const Row = struct { tag: Tag, text: Symbol, origin: Tokens.Origin };
const Writer = struct {
    c: *Crate,
    t: *const tree.Tree,
    v: tt.View,
    buffer: ids.Buffer,
    rows: std.MultiArrayList(Row) = .empty,
    /// The next token to copy.
    at: u32 = 0,

    fn paren(w: *Writer, tag: Tag, at: u32) !void {
        try w.rows.append(w.c.work, .{ .tag = tag, .text = .empty, .origin = w.v.origin(at) });
    }

    fn copy(w: *Writer, first: u32, last: u32) !void {
        try w.rows.ensureUnusedCapacity(w.c.work, last - first);
        for (first..last) |i| {
            const tag = w.v.tokens.tags[i];
            var text = w.v.tokens.text.at(i);
            if (text == .empty and (tag == .doc_outer or tag == .doc_inner)) text = try w.comment(i);
            w.rows.appendAssumeCapacity(.{ .tag = tag, .text = text, .origin = w.v.origin(@intCast(i)) });
        }
    }

    /// The doc comment at a token of a file. See `files.zig` `spell`.
    fn comment(w: *Writer, i: usize) error{ OutOfMemory, UndecidedMacroInput }!Symbol {
        const text = w.c.texts.getPtr(w.buffer) orelse return error.UndecidedMacroInput;
        const bytes = text.bytes orelse return error.UndecidedMacroInput;
        const source = @import("../syntax/source.zig");
        return source.intern(w.c.work, w.v.symbols, source.comment(bytes, w.v.tokens.starts.?.at(i)));
    }

    fn upto(w: *Writer, end: u32) !void {
        if (end < w.at) return error.MacroInputOrder;
        try w.copy(w.at, end);
        w.at = end;
    }

    fn spanOf(w: *const Writer, n: tree.Index) !Bounds {
        const first = @backingInt(w.t.token(n));
        const tags = w.v.tokens.tags;
        if (w.t.tag(n) == .doc) return .{ .first = first, .last = first + 1 };
        if (w.t.tag(n) != .attr or tags[first] != .pound) return error.MacroInputAttribute;
        const open = first + 1 + @as(u32, @intFromBool(tags[first + 1] == .bang));
        if (tags[open] != .l_bracket) return error.MacroInputAttribute;
        return .{ .first = first, .last = w.v.mate(open) + 1 };
    }

    /// The written attributes, which stand together before what they mark.
    fn region(w: *const Writer, list: tree.List) !?Bounds {
        if (list.len == 0) return null;
        var nodes = w.t.list(list);
        // The clauses of a signature follow it, and a macro sees them there.
        while (nodes.len != 0 and clause(w.t, nodes[nodes.len - 1])) nodes.len -= 1;
        if (nodes.len == 0) return null;
        return .{ .first = (try w.spanOf(nodes[0])).first, .last = (try w.spanOf(nodes[nodes.len - 1])).last };
    }

    /// `cfg_attr` made some of these, and they have no brackets of their own.
    fn attribute(w: *Writer, n: tree.Index) !void {
        if (clause(w.t, n)) return;
        const first = @backingInt(w.t.token(n));
        if (w.t.tag(n) == .doc or w.v.tokens.tags[first] == .pound) {
            const s = try w.spanOf(n);
            return w.copy(s.first, s.last);
        }
        const x = w.t.as(.attr, n);
        var origin = w.v.origin(first);
        origin.joint = false;
        try w.rows.append(w.c.work, .{ .tag = .pound, .text = .empty, .origin = origin });
        try w.rows.append(w.c.work, .{ .tag = .l_bracket, .text = .empty, .origin = origin });
        try w.copy(first, @backingInt(x.args.end) + @intFromBool(x.is_unsafe == .yes));
        try w.rows.append(w.c.work, .{ .tag = .r_bracket, .text = .empty, .origin = origin });
    }

    /// Generic parameters, variants or fields. `closed`: a delimiter ends the list.
    fn parts(
        w: *Writer,
        list: tree.List,
        closed: bool,
    ) error{ OutOfMemory, MacroInputOrder, MacroInputAttribute, UndecidedMacroInput, UnsupportedMacroInputCfg }!void {
        for (0..list.len) |i| {
            const n = w.t.list(list)[i];
            const p: Place = .{ .buffer = w.buffer, .node = n };
            const x: struct { attrs: tree.List, inside: tree.List } = switch (w.t.get(n)) {
                inline .field, .param_type, .param_const, .param_lifetime => |y| .{ .attrs = y.attrs, .inside = .{} },
                .variant => |y| .{ .attrs = y.attrs, .inside = fields(w.t, y.data) },
                else => return error.UndecidedMacroInput,
            };
            const marks = try w.region(x.attrs);
            if (!w.c.active(p)) {
                const first = w.outside(marks.?.first);
                try w.upto(first);
                w.at = if (i + 1 < list.len)
                    try w.start(w.t.list(list)[i + 1])
                else if (closed)
                    w.v.mate(try w.start(w.t.list(list)[0]) - 1)
                else
                    return error.UnsupportedMacroInputCfg;
                continue;
            }
            if (marks) |m| {
                try w.upto(m.first);
                var d = w.c.owners.get(p) orelse return error.UndecidedMacroInput;
                if (w.c.column(d, .kind) == .constructor) d = w.c.column(d, .parent);
                for (w.c.attrs(d)) |own| try w.attribute(own.node);
                w.at = m.last;
            }
            try w.parts(x.inside, true);
        }
    }

    fn start(w: *const Writer, n: tree.Index) !u32 {
        const list = switch (w.t.get(n)) {
            inline .field, .variant, .param_type, .param_const, .param_lifetime => |x| x.attrs,
            else => return error.UndecidedMacroInput,
        };
        const m = try w.region(list) orelse return w.outside(@backingInt(w.t.token(n)));
        return w.outside(m.first);
    }

    /// An invisible group can start with the part, as `$vis` does.
    fn outside(w: *const Writer, token: u32) u32 {
        var i = token;
        while (i > 0 and w.v.tokens.tags[i - 1] == .open_none) i -= 1;
        return i;
    }

    fn finish(w: *Writer, end: u32) !Input {
        const a = w.c.work;
        const n: u32 = @intCast(w.rows.len);
        try w.rows.append(a, .{ .tag = .eof, .text = .empty, .origin = w.v.origin(end) });
        const s = w.rows.slice();
        const v = try tt.index(
            a,
            w.v.symbols,
            .{
                .tags = s.items(.tag),
                .text = .{ .all = s.items(.text) },
                .origin = .{ .loose = s.items(.origin) },
                .edition = w.v.tokens.edition,
            },
            w.buffer,
        );
        const input = try tt.macroInput(a, v, 0, n, .str);
        return .{ .view = input.view, .first = input.start, .last = input.end };
    }
};

/// For tests: a macro crate, and who answers its calls.
pub const Fake = struct {
    a: A,
    batches: u32 = 0,
    inputs: std.ArrayList(Str) = .empty,

    pub const macros =
        \\pub struct S;
        \\#[proc_macro] pub fn build(i: S) -> S { i }
        \\#[proc_macro] pub fn again(i: S) -> S { i }
        \\#[proc_macro] pub fn broken(i: S) -> S { i }
        \\#[proc_macro] pub fn placed(i: S) -> S { i }
        \\#[proc_macro_attribute] pub fn wrap(_: S, i: S) -> S { i }
        \\#[proc_macro_attribute] pub fn derive(_: S, i: S) -> S { i }
        \\#[proc_macro_attribute] pub fn bind(_: S, i: S) -> S { i }
        \\#[proc_macro_derive(Bound, attributes(bind))] pub fn derive_bound(i: S) -> S { i }
        \\#[proc_macro_derive(Call)] pub fn derive_call(i: S) -> S { i }
        \\#[proc_macro_derive(Show, attributes(show, default))] pub fn derive_show(i: S) -> S { i }
    ;

    pub fn read(_: A, source: Str) anyerror!Str {
        return source;
    }

    /// Answers `build!(..)` with its input, `again!(..)` with itself, and a derive with one module.
    pub fn run(context: *anyopaque, c: *Crate, calls: []const Call, answers: []Answer) anyerror!void {
        const f: *Fake = @ptrCast(@alignCast(context));
        f.batches += 1;
        for (calls, answers) |call, *answer| {
            try std.testing.expectEqual(call.macro, c.contexts.items[@backingInt(call.context) - 1].macro);
            var text: std.ArrayList(u8) = .empty;
            if (call.args) |x| for (x.first..x.last) |i| try text.print(f.a, "{s} ", .{x.view.word(@intCast(i))});
            if (call.args != null) try text.appendSlice(f.a, "=>");
            for (call.input.first..call.input.last) |i| {
                if (text.items.len != 0) try text.append(f.a, ' ');
                try text.appendSlice(f.a, call.input.view.word(@intCast(i)));
            }
            try f.inputs.append(f.a, text.items);
            const name = c.text(c.column(call.macro, .name));
            const out = if (mem.eql(u8, name, "derive_call"))
                "macro_rules! given { () => { 7 } }"
            else if (call.kind == .derive)
                try fmt.allocPrint(
                    f.a,
                    "mod derived{d} {{ pub struct Out; }} macro_rules! made {{ () => {{ 7 }} }}",
                    .{f.inputs.items.len},
                )
            else if (mem.eql(u8, name, "again"))
                "m::again!{}"
            else if (mem.eql(u8, name, "bind"))
                try fmt.allocPrint(
                    f.a,
                    "#[derive(::m::Bound)] #[bind()] {s}",
                    .{text.items[mem.find(u8, text.items, "=>").? + 2 ..]},
                )
            else if (mem.eql(u8, name, "broken")) {
                answer.* = .{ .panicked = "no" };
                continue;
            } else text.items[if (mem.find(u8, text.items, "=>")) |i| i + 2 else 0..];
            var tokens = (try tt.lex(f.a, c.symbols, out, .rust2021)).tokens;
            if (mem.eql(u8, name, "placed") or mem.eql(u8, name, "derive_call")) {
                const origin = try f.a.alloc(Tokens.Origin, tokens.tags.len);
                @memset(origin, call.site);
                tokens.origin = .{ .loose = origin };
            }
            answer.* = .{ .tokens = tokens };
        }
    }
};

test "rust.names procedural macros run in batches, and see their input after cfg" {
    const t = std.testing;
    const front = @import("crate.zig");
    const generated_fn = " macro_rules! outer { () => { fn f() { struct Local; m::build!{} } } } outer!();";
    const generated_expr = " macro_rules! outer { () => { fn f() -> u8 { m::build!(7) } } } outer!();";
    const generated_mod = " macro_rules! outer { () => { mod child; } } outer!();";
    const format_operand =
        \\#[rustc_builtin_macro(format_args)] macro_rules! render { () => {} }
        \\fn f() { let _ = render!("{}", { fn g() -> u8 { m::build!(7) } g() }); }
    ;
    const concatenate = " #[rustc_builtin_macro(concat)] macro_rules! join { () => {} }";
    const eager_mod = " macro_rules! outer { () => { mod eager; } } outer!();";
    const eager_operand = concatenate ++
        \\#[rustc_builtin_macro(format_args)] macro_rules! render { () => {} }
        \\fn f() { let _ = render!("{}", join!(m::build!(7))); }
    ;
    const lang_value = " #[lang = m::build!(\"thing\")] struct A;";
    const generated_block =
        " macro_rules! outer { () => {{ struct Local; m::build!{} }} } fn f() { let _ = outer!(); }";
    for ([_]struct { Str, u32, []const Str, []const Str }{
        .{ "use m::Show; #[derive(Show)] struct A;", 1, &.{"struct A ;"}, &.{} },
        .{
            "#[derive(m::Show, m::Show)] #[show(x)] struct A { #[show] a: u8, #[cfg(no)] b: u8 }",
            1,
            &.{
                "# [ show ( x ) ] struct A { # [ show ] a : u8 , }",
                "# [ show ( x ) ] struct A { # [ show ] a : u8 , }",
            },
            &.{},
        },
        .{
            "#[cfg_attr(all(), derive(m::Show), show = \"y\")] pub enum E { #[default] A, #[cfg(no)] B { x: u8 }, C(#[cfg(no)] u8, #[cfg(all())] u8) }",
            1,
            &.{"# [ show = \"y\" ] pub enum E { # [ default ] A , C ( # [ cfg ( all ( ) ) ] u8 ) }"},
            &.{},
        },
        .{
            "/// Text\n#[derive(m::Show)] struct A<#[show] T: m::S>(T);",
            1,
            &.{"# [ doc = \" Text\" ] struct A < # [ show ] T : m :: S > ( T ) ;"},
            &.{},
        },
        // Both calls share a batch. What they declare is resolved before a derive runs.
        .{
            "use names::Show; m::build!{ mod names { pub use m::Show; } } m::build!{ struct B; } #[derive(Show)] struct A;",
            2,
            &.{ "mod names { pub use m :: Show ; }", "struct B ;", "struct A ;" },
            &.{},
        },
        .{
            "m::build!{ #[derive(m::Show)] struct B; }",
            2,
            &.{ "# [ derive ( m :: Show ) ] struct B ;", "struct B ;" },
            &.{},
        },
        .{ "fn f() -> u8 { m::build!(7) }", 1, &.{"7"}, &.{} },
        // A call does not see a macro for attributes, and an attribute does not see one for calls.
        .{ "use m::build as go; fn f() -> u8 { use m::wrap as go; go!(7) }", 1, &.{"7"}, &.{} },
        .{ "use m::wrap as go; fn f() { use m::build as go; #[go] struct B; }", 1, &.{"=> struct B ;"}, &.{} },
        .{
            "use m::wrap as go; fn f() { macro_rules! made { () => {} } use made as go; #[go] struct B; }",
            1,
            &.{"=> struct B ;"},
            &.{},
        },
        // A derive or an attribute in a body can give the macro that a later statement calls (proc-macro-hack).
        .{
            "macro_rules! date { () => {{ #[derive(::m::Call)] enum E { A } given!() }} } static S: u8 = date!(); fn f() -> u8 { date!() }",
            2,
            &.{ "enum E { A }", "enum E { A }" },
            &.{},
        },
        .{
            "fn f() -> u8 { #[m::wrap] macro_rules! given { () => { 7 } } given!() }",
            1,
            &.{"=> macro_rules ! given { ( ) => { 7 } }"},
            &.{},
        },
        .{
            "fn f() -> u8 { #[m::wrap] #[derive(m::Call)] enum E { A } given!() }",
            2,
            &.{ "=> # [ derive ( m :: Call ) ] enum E { A }", "enum E { A }" },
            &.{},
        },
        .{ "fn f() -> u8 { given!(); #[derive(m::Call)] enum E { A } 7 }", 1, &.{"enum E { A }"}, &.{"given"} },
        // A builtin reads the text that the macro gives.
        .{
            "#[rustc_builtin_macro(compile_error)] macro_rules! say {()=>{}} #[rustc_builtin_macro(concat)] macro_rules! join {()=>{}} macro_rules! same {($x:expr)=>{$x}} fn f() { say!(join!(\"a\", m::build!(\"b\"))); } say!(same!(m::build!(\"c\")));",
            2,
            &.{ "\"c\"", "\"b\"" },
            &.{ "c", "ab" },
        },
        .{
            "#[rustc_builtin_macro(compile_error)] macro_rules! say {()=>{}} say!(m::broken!(1));",
            1,
            &.{"1"},
            &.{"broken panicked: no"},
        },
        .{ "fn f() { #[derive(m::Show)] struct Inner; let _: derived1::Out; }", 1, &.{"struct Inner ;"}, &.{} },
        // As proc_macro_hack has it: the derive of an item writes the macro that the next line calls.
        .{ "fn f() -> u8 { #[derive(m::Show)] enum I {} made!() }", 1, &.{"enum I { }"}, &.{} },
        .{ "static X: u8 = { #[derive(m::Show)] enum I {} made!() };", 1, &.{"enum I { }"}, &.{} },
        .{
            "macro_rules! date { () => {{ #[derive(m::Show)] enum I {} made!() }} } fn f() -> u8 { date!() }",
            1,
            &.{"enum I { }"},
            &.{},
        },
        .{
            "fn f() -> u8 { #[cfg_attr(all(), derive(m::Show))] #[m::wrap] enum I {} { made!() } }",
            2,
            &.{ "=> enum I { }", "# [ m :: wrap ] enum I { }" },
            &.{},
        },
        .{ "fn f() -> u8 { let x = made!(); #[derive(m::Show)] enum I {} x }", 1, &.{"enum I { }"}, &.{"made"} },
        .{
            "macro_rules! date { () => {{ #[derive(m::Show)] enum I {} made!() }} } static X: u8 = date!();",
            1,
            &.{"enum I { }"},
            &.{},
        },
        .{
            "#[derive(m::Show)] struct A { #[other] a: u8 } struct B { #[show] b: u8 }",
            1,
            &.{"struct A { # [ other ] a : u8 }"},
            &.{ "other", "show" },
        },
        // The answer replaces the item, whose later attributes act on it. A cfg acts first.
        .{
            "use m::wrap; #[wrap(a, b)] #[inline] /// Text\npub fn f() {}",
            1,
            &.{"a , b => # [ inline ] # [ doc = \" Text\" ] pub fn f ( ) { }"},
            &.{},
        },
        .{
            "#[m::wrap] #[cfg_attr(all(), m::wrap(2))] #[cfg(all())] #[derive(m::Show)] struct A;",
            3,
            &.{
                "=> # [ m :: wrap ( 2 ) ] # [ derive ( m :: Show ) ] struct A ;",
                "2 => # [ derive ( m :: Show ) ] struct A ;",
                "struct A ;",
            },
            &.{},
        },
        .{
            "#[m::wrap] #[cfg(any())] struct A; #[m::wrap] mod n { #![allow(x)] fn g() {} }",
            1,
            &.{"=> mod n { # ! [ allow ( x ) ] fn g ( ) { } }"},
            &.{},
        },
        .{
            "struct A; impl A { #[m::wrap] fn f(&self) {} } trait T { #[m::wrap] fn g(&mut self, x: u8); } extern \"C\" { #[m::wrap] fn h(); }",
            1,
            &.{ "=> fn f ( & self ) { }", "=> fn g ( & mut self , x : u8 ) ;", "=> fn h ( ) ;" },
            &.{},
        },
        .{ "fn f() { #[m::wrap] fn g() {} g() }", 1, &.{"=> fn g ( ) { }"}, &.{} },
        // A call brings the name of an attribute. A name that nothing brings is a helper or an error.
        .{
            "#[late] struct A; m::build!{ use m::wrap as late; }",
            2,
            &.{ "use m :: wrap as late ;", "=> struct A ;" },
            &.{},
        },
        .{
            "#[derive(m::Show)] #[show] struct A; #[other] struct B; #[other] fn f() {}",
            1,
            &.{"# [ show ] struct A ;"},
            &.{ "other", "other" },
        },
        // A derive reads the item as it stands in front of an attribute macro, which gets it without that derive.
        .{
            "#[allow(x)] #[derive(m::Show)] #[m::wrap(1)] #[show(x)] #[derive(m::Show)] #[m::wrap(2)] struct S<T> { #[cfg(any())] gone: u8, #[show] a: T }",
            3,
            &.{
                "1 => # [ allow ( x ) ] # [ show ( x ) ] # [ derive ( m :: Show ) ] # [ m :: wrap ( 2 ) ] struct S < T > { # [ cfg ( any ( ) ) ] gone : u8 , # [ show ] a : T }",
                "2 => # [ allow ( x ) ] # [ show ( x ) ] struct S < T > { # [ cfg ( any ( ) ) ] gone : u8 , # [ show ] a : T }",
                "# [ allow ( x ) ] # [ m :: wrap ( 1 ) ] # [ show ( x ) ] # [ derive ( m :: Show ) ] # [ m :: wrap ( 2 ) ] struct S < T > { # [ show ] a : T }",
                "# [ allow ( x ) ] # [ show ( x ) ] # [ m :: wrap ( 2 ) ] struct S < T > { # [ show ] a : T }",
            },
            &.{},
        },
        .{
            "fn f() { #[derive(m::Show)] #[m::wrap] enum E { #[show] A, #[default] B } }",
            2,
            &.{
                "=> enum E { # [ show ] A , # [ default ] B }",
                "# [ m :: wrap ] enum E { # [ show ] A , # [ default ] B }",
            },
            &.{},
        },
        .{ "#[m::wrap] struct A { #[show] a: u8 }", 1, &.{"=> struct A { # [ show ] a : u8 }"}, &.{"show"} },
        // A name in scope comes before the compiler's own `derive`.
        .{ "use m::derive; #[derive(B!, Copy)] struct A;", 1, &.{"B ! , Copy => struct A ;"}, &.{} },
        .{
            "#[derive(Clone, X!)] struct A; #[cfg(no)] mod n {} use m::derive; mod k { #[derive()] struct B; }",
            1,
            &.{"Clone , X ! => struct A ;"},
            &.{},
        },
        .{ "#[cfg(no)] use m::derive; #[derive(m::Show)] struct A;", 1, &.{"struct A ;"}, &.{} },
        .{
            "mod n { pub use ::m::derive; } mod k { use super::n::derive; #[derive(B!)] #[m::wrap] pub struct A; }",
            2,
            &.{ "B ! => # [ m :: wrap ] pub struct A ;", "=> pub struct A ;" },
            &.{},
        },
        .{
            "mod n { pub use ::m::derive; } use n::*; mod k { use super::*; #[derive(B!)] struct A; }",
            1,
            &.{"B ! => struct A ;"},
            &.{},
        },
        .{
            "use m::*; #[derive(B!)] struct A; mod k { #[derive(::m::Show)] struct A; }",
            2,
            &.{ "B ! => struct A ;", "struct A ;" },
            &.{},
        },
        .{ "mod k { #[derive(B!)] struct A; } #[macro_use] extern crate m;", 1, &.{"B ! => struct A ;"}, &.{} },
        .{ "mod k { #[derive(::m::Show)] struct A; } extern crate m;", 1, &.{"struct A ;"}, &.{} },
        // A helper of a derive before it comes before a macro in scope, but not behind it.
        .{ "use m::wrap as show; #[derive(m::Show)] #[show(x)] struct A;", 1, &.{"# [ show ( x ) ] struct A ;"}, &.{} },
        .{
            "use m::wrap as show; #[show(x)] #[derive(m::Show)] #[show(y)] struct A;",
            2,
            &.{ "x => # [ derive ( m :: Show ) ] # [ show ( y ) ] struct A ;", "# [ show ( y ) ] struct A ;" },
            &.{},
        },
        .{
            "use m::wrap as show; #[derive(Late)] #[show] struct A; m::build!{ use m::Show as Late; }",
            2,
            &.{ "use m :: Show as Late ;", "# [ show ] struct A ;" },
            &.{},
        },
        .{
            "use m::{wrap as show, wrap as visited}; #[derive(m::Show)] #[show(x)] #[visited] struct A;",
            2,
            &.{ "=> # [ show ( x ) ] struct A ;", "# [ show ( x ) ] # [ visited ] struct A ;" },
            &.{},
        },
        // An attribute macro that hands its item on to a derive with a helper of its own name.
        .{
            "use m::bind; #[bind(private)] struct A;",
            2,
            &.{ "private => struct A ;", "# [ bind ( ) ] struct A ;" },
            &.{},
        },
        .{
            "#[m::bind] struct A; mod n { use m::bind; #[bind] #[inline] pub(crate) struct B { b: u8 } }",
            2,
            &.{
                "=> struct A ;",
                "=> # [ inline ] pub ( crate ) struct B { b : u8 }",
                "# [ bind ( ) ] struct A ;",
                "# [ bind ( ) ] # [ inline ] pub ( crate ) struct B { b : u8 }",
            },
            &.{},
        },
        // Imported attributes and function-like calls stay in source order beside qualified attributes in one batch.
        .{
            "mod a { use m::wrap; #[wrap(first)] pub struct A; } mod b { #[m::wrap(second)] pub struct B; }",
            1,
            &.{ "first => pub struct A ;", "second => pub struct B ;" },
            &.{},
        },
        .{
            "m::build!{ struct A; } #[m::wrap(second)] struct B;",
            1,
            &.{ "struct A ;", "second => struct B ;" },
            &.{},
        },
        .{
            "use m::wrap; #[wrap(first)] struct A; m::build!{ struct B; }",
            1,
            &.{ "first => struct A ;", "struct B ;" },
            &.{},
        },
        // Deferred declarative macro output keeps its call site's position before later qualified attributes.
        .{
            \\mod a { use crate::emit; emit!(); }
            \\mod b { #[m::wrap(second)] pub struct B; }
            \\#[macro_export] macro_rules! emit { () => { #[m::wrap(first)] pub struct A; }; }
            ,
            1,
            &.{ "first => pub struct A ;", "second => pub struct B ;" },
            &.{},
        },
        // Ordinary and replaced derives sort together by item source order, keeping multiple derives in order.
        .{
            \\#[derive(m::Show, m::Call)] #[m::wrap(first)] struct A;
            \\#[derive(m::Show)] struct B;
            \\type Check = (derived2::Out, derived4::Out);
            ,
            2,
            &.{
                "first => struct A ;",
                "# [ m :: wrap ( first ) ] struct A ;",
                "# [ m :: wrap ( first ) ] struct A ;",
                "struct B ;",
            },
            &.{},
        },
        // A directly guarded module keeps its source position before later siblings in the same batch.
        .{
            \\#[rustc_builtin_macro(cfg_accessible)] pub macro exists($t:tt) {}
            \\#[crate::exists(crate::Target)] mod a { #[m::wrap(first)] pub struct A; }
            \\mod b { #[m::wrap(second)] pub struct B; }
            \\pub struct Target;
            ,
            1,
            &.{ "first => pub struct A ;", "second => pub struct B ;" },
            &.{},
        },
        // Repeated guards on one item (waking across two guard rounds) keep its original source position.
        .{
            \\#[rustc_builtin_macro(cfg_accessible)] pub macro exists($t:tt) {}
            \\mod a {
            \\    #[crate::exists(crate::Target)]
            \\    #[crate::exists(crate::inner::Second)]
            \\    #[m::wrap(first)]
            \\    pub struct A;
            \\}
            \\mod b { #[m::wrap(second)] pub struct B; }
            \\#[crate::exists(crate::Target)] mod inner { pub struct Second; }
            \\pub struct Target;
            ,
            1,
            &.{
                "first => # [ crate :: exists ( crate :: Target ) ] " ++
                    "# [ crate :: exists ( crate :: inner :: Second ) ] pub struct A ;",
                "second => pub struct B ;",
            },
            &.{},
        },
        // Derive-before-attribute pairs keep source order for both attributes and derives across modules.
        .{
            \\mod a { use m::wrap; #[derive(m::Show)] #[wrap(first)] pub struct A; }
            \\mod b { #[derive(m::Show)] #[m::wrap(second)] pub struct B; }
            ,
            2,
            &.{
                "first => pub struct A ;",
                "second => pub struct B ;",
                "# [ wrap ( first ) ] pub struct A ;",
                "# [ m :: wrap ( second ) ] pub struct B ;",
            },
            &.{},
        },
        // `$crate::word` would find nothing: the answer's `word!` is not of the template.
        .{
            "macro_rules! word {()=>{struct W;}} #[macro_export(local_inner_macros)] macro_rules! outer {()=>{m::placed!{word!{}}}} outer!{} type T = W;",
            1,
            &.{"word ! { }"},
            &.{},
        },
        .{ "m::broken!{}", 1, &.{""}, &.{"broken panicked: no"} },
        .{ "#![recursion_limit = \"3\"] m::again!{}", 3, &.{ "", "", "" }, &.{"item macro call"} },
        .{ "#![recursion_limit = \"1\"]" ++ generated_block, 0, &.{}, &.{"macro call"} },
        .{ "#![recursion_limit = \"2\"]" ++ generated_block, 1, &.{""}, &.{} },
        .{ "#![recursion_limit = \"1\"]" ++ generated_fn, 0, &.{}, &.{"macro call"} },
        .{ "#![recursion_limit = \"2\"]" ++ generated_fn, 1, &.{""}, &.{} },
        .{ "#![recursion_limit = \"1\"]" ++ generated_expr, 0, &.{}, &.{"macro call"} },
        .{ "#![recursion_limit = \"2\"]" ++ generated_expr, 1, &.{"7"}, &.{} },
        .{ "#![recursion_limit = \"1\"]" ++ format_operand, 0, &.{}, &.{"macro call"} },
        .{ "#![recursion_limit = \"2\"]" ++ format_operand, 1, &.{"7"}, &.{} },
        .{ "#![recursion_limit = \"1\"]" ++ generated_mod, 0, &.{}, &.{"macro call"} },
        .{ "#![recursion_limit = \"2\"]" ++ generated_mod, 1, &.{"7"}, &.{} },
        .{ "#![recursion_limit = \"2\"]" ++ eager_mod, 0, &.{}, &.{"concat"} },
        .{ "#![recursion_limit = \"3\"]" ++ eager_mod, 1, &.{"7"}, &.{} },
        .{ "#![recursion_limit = \"2\"]" ++ eager_operand, 0, &.{}, &.{"concat"} },
        .{ "#![recursion_limit = \"3\"]" ++ eager_operand, 1, &.{"7"}, &.{} },
        .{ "#![recursion_limit = \"0\"]" ++ lang_value, 0, &.{}, &.{"lang"} },
        .{ "#![recursion_limit = \"1\"]" ++ lang_value, 1, &.{"\"thing\""}, &.{} },
    }) |case| {
        errdefer std.debug.print("{s}\n", .{case[0]});
        var arena = std.heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const syms = try a.create(front.Symbols);
        try syms.init(a);
        defer syms.deinit();
        const m = try a.create(Crate);
        m.* = try front.build(a, .{
            .symbols = syms,
            .id = @fromBackingInt(0),
            .name = "m",
            .file = Fake.macros,
            .read = Fake.read,
            .edition = .rust2021,
        });
        try t.expectEqual(0, m.faults().len);
        var fake: Fake = .{ .a = a };
        const c = try front.build(a, .{
            .symbols = syms,
            .id = @fromBackingInt(1),
            .name = "sample",
            .file = case[0],
            .read = struct {
                fn read(_: A, file: Str) !Str {
                    if (mem.eql(u8, file, "child.rs")) return "pub fn f() -> u8 { m::build!(7) }";
                    if (mem.eql(u8, file, "eager.rs")) return concatenate ++ "fn f() { let _ = join!(m::build!(7)); }";
                    if (mem.endsWith(u8, file, "/mod.rs")) return error.FileNotFound;
                    return file;
                }
            }.read,
            .edition = .rust2021,
            .deps = &.{.{ .name = "m", .crate = m }},
            .expander = .{ .context = &fake, .run = Fake.run },
        });
        errdefer for (c.faults()) |f| std.debug.print("{t} {s}\n", .{ f.code, f.text });
        errdefer for (fake.inputs.items) |x| std.debug.print("input {s}\n", .{x});
        try t.expectEqual(case[3].len, c.faults().len);
        for (case[3], c.faults()) |want, got| try t.expectEqualStrings(want, got.text);
        try t.expectEqual(case[1], fake.batches);
        // What a macro replaced is not left to a walk over the body around it.
        if (mem.startsWith(u8, case[0], "fn f() { #[m::wrap]")) {
            var gone: u32 = 0;
            for (c.inactive.settled.?.words) |bits| gone += @popCount(bits);
            try t.expectEqual(1, gone);
        }
        try t.expectEqual(case[2].len, fake.inputs.items.len);
        for (case[2], fake.inputs.items) |want, got| try t.expectEqualStrings(want, got);
    }
}
