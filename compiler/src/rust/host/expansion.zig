//! Validate a worker frame before publishing it to names. Handles are
//! expansion-local and index only the caller-supplied origin table.
const std = @import("std");
const b = @import("bridge.zig");
const tt = @import("../names/tt.zig");
const names = @import("../names/crate.zig");
const Tokens = @import("../syntax/tokens.zig").Tokens;
const ids = @import("../ids.zig");
const macros = @import("macros.zig");
const A = std.mem.Allocator;
const S = []const u8;

/// The defining crate supplies the edition and the file that defines the macro supplies its language.
pub fn siteOf(c: *const names.Crate, macro: macros.Registered, site: Tokens.Origin) Tokens.Origin {
    var out = site;
    out.capture.variable = .none;
    out.joint = false;
    out.provenance = .invocation;
    out.edition = c.home(macro.def).options.edition;
    out.blaze_file = macro.blaze_file;
    return out;
}

const TokenTag = @import("../syntax/tokens.zig").Tag;
const scan = @import("../syntax/lex_scan.zig");
const heap = std.heap;
const mem = std.mem;
const Index = scan.Scanner(.index);

fn originFor(spans: []const Tokens.Origin, span: b.Span) !Tokens.Origin {
    const id = @backingInt(span);
    if (id == 0 or id > spans.len) return error.UnknownBridgeSpan;
    var origin = spans[id - 1];
    origin.joint = false;
    return origin;
}

/// The origins of every span of an answer: the sent ones, then the derived.
pub fn allOrigins(
    a: A,
    sent: []const Tokens.Origin,
    derived: []const @import("server.zig").Derived,
) ![]const Tokens.Origin {
    if (derived.len == 0) return sent;
    const out = try a.alloc(Tokens.Origin, sent.len + derived.len);
    @memcpy(out[0..sent.len], sent);
    for (out[sent.len..], derived) |*o, d| {
        const place = try originFor(sent, d.place);
        const context = try originFor(sent, d.context);
        o.* = .{
            .span = place.span,
            .provenance = place.provenance,
            .context = context.context,
            .edition = context.edition,
            .blaze_file = context.blaze_file,
        };
    }
    return out;
}

const dollar_crate = "$crate";

fn identifier(symbol: S) !TokenTag {
    if (symbol.len == 0) return error.EmptyMacroIdentifier;
    const token = Index.nextToken(false, symbol);
    const tag: TokenTag = @fromBackingInt(@backingInt(token.tag));
    if (token.end != symbol.len or tag == .raw_ident or !tt.ident(tag)) return error.InvalidMacroIdentifier;
    return tag;
}

const Literal = @FieldType(b.Tree, "literal");
const Quote = struct { tag: TokenTag, prefix: S = "", delimiter: u8 = '"', hashes: u8 = 0 };

pub fn literal(a: A, buf: *std.ArrayList(u8), value: Literal) !TokenTag {
    const spec: Quote = switch (value.kind) {
        .integer => .{ .tag = .int_lit, .delimiter = 0 },
        .float => .{ .tag = .float_lit, .delimiter = 0 },
        .byte => .{ .tag = .byte_lit, .prefix = "b", .delimiter = '\'' },
        .char => .{ .tag = .char_lit, .delimiter = '\'' },
        .str => .{ .tag = .str_lit },
        .byte_str => .{ .tag = .byte_str_lit, .prefix = "b" },
        .c_str => .{ .tag = .c_str_lit, .prefix = "c" },
        .str_raw => |n| .{ .tag = .raw_str_lit, .prefix = "r", .hashes = n },
        .byte_str_raw => |n| .{ .tag = .raw_byte_str_lit, .prefix = "br", .hashes = n },
        .c_str_raw => |n| .{ .tag = .raw_c_str_lit, .prefix = "cr", .hashes = n },
        .err_with_guarantee => return error.InvalidMacroLiteral,
    };
    const hashes: [255]u8 = @splat('#');
    try buf.appendSlice(a, spec.prefix);
    try buf.appendSlice(a, hashes[0..spec.hashes]);
    if (spec.delimiter != 0) try buf.append(a, spec.delimiter);
    try buf.appendSlice(a, value.symbol);
    if (spec.delimiter != 0) try buf.append(a, spec.delimiter);
    try buf.appendSlice(a, hashes[0..spec.hashes]);
    if (buf.items.len == 0) return error.InvalidMacroLiteral;
    if (spec.delimiter != 0) {
        const token = Index.nextToken(false, buf.items);
        if (token.end != buf.items.len or @backingInt(token.tag) != @backingInt(spec.tag)) {
            return error.InvalidMacroLiteral;
        }
    }
    if (value.suffix) |suffix| {
        _ = try identifier(suffix);
        try buf.appendSlice(a, suffix);
    }
    if (spec.delimiter == 0) {
        const token = scan.Scanner(.parser).nextToken(false, buf.items);
        const tag: TokenTag = @fromBackingInt(@backingInt(token.tag));
        // The bridge calls `1f64` an integer with a suffix; the parser calls it a float.
        const floated = tag == .float_lit and spec.tag == .int_lit and value.suffix != null;
        if (token.end != buf.items.len or (tag != spec.tag and !floated)) return error.InvalidMacroLiteral;
        return tag;
    }
    return spec.tag;
}

pub fn tokens(a: A, symbols: *tt.Symbols, frame: S, spans: []const Tokens.Origin, call: Tokens.Origin) !Tokens {
    var r = b.Reader{ .rest = frame };
    const n = try r.number(u64);
    if (n > r.rest.len / 7 or n > 2_000_000) return error.InvalidMacroFrameSize;
    const count: usize = @intCast(n);
    const groups = @import("groups.zig");
    try groups.validate(frame, spans.len);
    var stack: groups.Stack = .{};
    const from = try a.alloc(Tokens.Origin, 2 * count + 1);
    const tags = try a.alloc(TokenTag, 2 * count + 1);
    const text = try a.alloc(ids.Symbol, 2 * count + 1);
    var scratch: std.ArrayList(u8) = .empty;
    defer scratch.deinit(a);
    var consumed: usize = 0;
    var written: usize = 0;
    // The arguments of a macro call end here. Its matcher needs the groups that a parser does not.
    var arguments: usize = 0;
    while (true) : (written +%= 1) {
        while (try stack.pop(consumed)) |end| {
            if (end.delimiter == .none) continue;
            from[written] = try originFor(spans, end.close);
            tags[written] = switch (end.delimiter) {
                .paren => .r_paren,
                .brace => .r_brace,
                .bracket => .r_bracket,
                .fragment => .close_none,
                .none => unreachable,
            };
            text[written] = .empty;
            written += 1;
        }
        if (consumed == count) break;
        const boundary = if (stack.depth == 0) count else stack.entries[stack.depth - 1].end;
        scratch.clearRetainingCapacity();
        const tree = try r.tree();
        consumed += 1;
        switch (tree) {
            .ident => |v| {
                from[written] = try originFor(spans, v.span);
                if (mem.eql(u8, v.symbol, dollar_crate)) {
                    if (from[written].context == .root) return error.UnboundMacroCrate;
                    tags[written] = .kw_crate;
                    text[written] = try symbols.intern("crate");
                    from[written].capture.dollar = true;
                    continue;
                }
                const tag = try identifier(v.symbol);
                // Only `$crate` names the crate of its macro.
                if (tag == .kw_crate) {
                    from[written].context = .root;
                    from[written].capture.dollar = false;
                }
                tags[written] = switch (v.prefix) {
                    .normal => tag,
                    .raw => .raw_ident,
                    .forced_keyword => return error.UnsupportedForcedKeyword,
                };
                text[written] = try symbols.intern(v.symbol);
            },
            .literal => |value| {
                var v = value;
                from[written] = try originFor(spans, v.span);
                // `Literal::i32_unsuffixed(-1)` is one tree and two tokens.
                if ((v.kind == .integer or v.kind == .float) and mem.startsWith(u8, v.symbol, "-")) {
                    tags[written] = .minus;
                    text[written] = .empty;
                    written += 1;
                    from[written] = from[written - 1];
                    v.symbol = v.symbol[1..];
                }
                tags[written] = try literal(a, &scratch, v);
                text[written] = try symbols.intern(scratch.items);
            },
            .punct => |v| {
                var first = try originFor(spans, v.span);
                if (v.ch == '\'') {
                    if (!v.joint or consumed == boundary) return error.InvalidMacroLifetime;
                    const next = try r.tree();
                    if (next != .ident) return error.InvalidMacroLifetime;
                    _ = try originFor(spans, next.ident.span);
                    _ = try identifier(next.ident.symbol);
                    try scratch.appendSlice(a, switch (next.ident.prefix) {
                        .normal => "'",
                        .raw => "'r#",
                        .forced_keyword => return error.UnsupportedForcedKeyword,
                    });
                    try scratch.appendSlice(a, next.ident.symbol);
                    tags[written] = .lifetime;
                    text[written] = try symbols.intern(scratch.items);
                    from[written] = first;
                    consumed += 1;
                    continue;
                }
                // Lex only the punctuation run. Concatenating arbitrary
                // tokens as source could turn two slashes into a comment.
                var chars: [3]u8 = undefined;
                chars[0] = v.ch;
                var look = r;
                var len: usize = 1;
                var joint = v.joint;
                while (joint and len < chars.len and consumed + len <= boundary) {
                    const next = try look.tree();
                    if (next != .punct) break;
                    chars[len] = next.punct.ch;
                    len += 1;
                    joint = next.punct.joint;
                }
                const tok = Index.nextToken(false, chars[0..len]);
                if (tok.tag == .invalid) return error.InvalidBridgePunctuation;
                first.joint = v.joint;
                for (1..tok.end) |_| {
                    const part = (try r.tree()).punct;
                    _ = try originFor(spans, part.span);
                    first.joint = part.joint;
                    consumed += 1;
                }
                from[written] = first;
                tags[written] = @fromBackingInt(@backingInt(tok.tag));
                text[written] = .empty;
            },
            .group => |g| {
                const origin = try originFor(spans, g.open);
                var group = g;
                if (g.delimiter == .fragment and origin.capture.wrap == .forward and consumed > arguments) {
                    group.delimiter = .none;
                }
                try stack.push(group, consumed, count);
                if (group.delimiter == .none) {
                    // The loop counts one token for each tree, and this has none.
                    written -%= 1;
                    continue;
                }
                const called = written > 0 and
                    (tags[written - 1] == .bang or
                        (written > 1 and tt.ident(tags[written - 1]) and tags[written - 2] == .bang));
                if (g.delimiter != .fragment and called and consumed > arguments) {
                    arguments = stack.entries[stack.depth - 1].end;
                }
                from[written] = origin;
                tags[written] = switch (g.delimiter) {
                    .paren => .l_paren,
                    .brace => .l_brace,
                    .bracket => .l_bracket,
                    .fragment => .open_none,
                    .none => unreachable,
                };
                text[written] = .empty;
            },
        }
    }
    if (r.rest.len != 0) return error.TrailingBridgeData;
    from[written] = call;
    tags[written] = .eof;
    text[written] = .empty;
    return .{
        .tags = tags[0 .. written + 1],
        .text = .{ .all = text[0 .. written + 1] },
        .origin = .{ .loose = from[0 .. written + 1] },
        .edition = call.edition,
    };
}

test "rust.host literal spellings and joint operator origins" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const symbols = try a.create(tt.Symbols);
    try symbols.init(a);
    const origin = Tokens.Origin{
        .context = .root,
        .edition = .rust2021,
        .blaze_file = false,
        .span = .{ .buffer = @fromBackingInt(0), .token = 34 },
    };
    const id: b.Span = @fromBackingInt(1);
    var bytes: [1024]u8 = undefined;
    const cases = [_]struct { b.Kind, S, S }{
        .{ .byte, "x", "b'x'" },
        .{ .char, "λ", "'λ'" },
        .{ .str, "a\\n", "\"a\\n\"" },
        .{ .byte_str, "a", "b\"a\"" },
        .{ .c_str, "a", "c\"a\"" },
        .{ .{ .str_raw = 2 }, "a\"", "r##\"a\"\"##" },
        .{ .{ .byte_str_raw = 1 }, "b", "br#\"b\"#" },
        .{ .{ .c_str_raw = 0 }, "c", "cr\"c\"" },
    };
    for (cases) |case| {
        const frame = try b.encode(
            &bytes,
            &.{.{ .literal = .{ .kind = case[0], .symbol = case[1], .suffix = null, .span = id } }},
        );
        const out = try tokens(a, symbols, frame, &.{origin}, origin);
        try t.expectEqualStrings(case[2], symbols.get(out.text.at(0)));
        try t.expectEqualDeep(origin, out.origin.at(0));
    }
    const negative = try tokens(
        a,
        symbols,
        try b.encode(&bytes, &.{.{ .literal = .{ .kind = .integer, .symbol = "-1", .suffix = "i8", .span = id } }}),
        &.{origin},
        origin,
    );
    try t.expectEqualSlices(TokenTag, &.{ .minus, .int_lit, .eof }, negative.tags);
    try t.expectEqualStrings("1i8", symbols.get(negative.text.at(1)));
    const floated = try tokens(
        a,
        symbols,
        try b.encode(&bytes, &.{.{ .literal = .{ .kind = .integer, .symbol = "0_", .suffix = "f64", .span = id } }}),
        &.{origin},
        origin,
    );
    try t.expectEqualSlices(TokenTag, &.{ .float_lit, .eof }, floated.tags);
    try t.expectEqualStrings("0_f64", symbols.get(floated.text.at(0)));
    const frame = try b.encode(&bytes, &.{
        .{ .punct = .{ .ch = '>', .joint = true, .span = id } },
        .{ .punct = .{ .ch = '>', .joint = true, .span = id } },
        .{ .punct = .{ .ch = '=', .joint = false, .span = id } },
        .{ .punct = .{ .ch = '/', .joint = true, .span = id } },
        .{ .punct = .{ .ch = '/', .joint = false, .span = id } },
        .{ .punct = .{ .ch = '\'', .joint = true, .span = id } },
        .{ .ident = .{ .symbol = "a", .prefix = .normal, .span = id } },
    });
    const out = try tokens(a, symbols, frame, &.{origin}, origin);
    try t.expectEqualSlices(TokenTag, &.{ .shr_eq, .slash, .slash, .lifetime, .eof }, out.tags);
    try t.expectEqualStrings("'a", symbols.get(out.text.at(3)));
    try t.expect(out.origin.at(1).joint and !out.origin.at(0).joint);
}

test "rust.host a parser sees through the groups that a program made or handed back" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const symbols = try a.create(tt.Symbols);
    try symbols.init(a);
    const root = Tokens.Origin{
        .context = .root,
        .edition = .rust2021,
        .blaze_file = false,
        .span = .{ .buffer = @fromBackingInt(0), .token = 0 },
    };
    var forward = root;
    forward.capture.wrap = .forward;
    const Way = enum { untouched, rebuilt };
    // Braces of the source stand for `$e:expr`, or for `$v:vis` if `forward`.
    for ([_]struct { Way, bool, S, []const TokenTag }{
        .{ .untouched, false, "{a}", &.{ .open_none, .ident, .close_none } },
        .{ .rebuilt, false, "{a}", &.{.ident} },
        .{ .rebuilt, false, "{}", &.{} },
        // Only the outer trees were taken from the stream.
        .{
            .rebuilt,
            false,
            "{{a}} [{a}]",
            &.{ .open_none, .ident, .close_none, .l_bracket, .open_none, .ident, .close_none, .r_bracket },
        },
        .{ .untouched, true, "{pub} a", &.{ .kw_pub, .ident } },
        .{ .untouched, true, "{} a", &.{.ident} },
        .{
            .untouched,
            true,
            "m!({pub}); {pub}",
            &.{ .ident, .bang, .l_paren, .open_none, .kw_pub, .close_none, .r_paren, .semi, .kw_pub },
        },
        .{
            .untouched,
            true,
            "m! n [{a}] {a}",
            &.{ .ident, .bang, .ident, .l_bracket, .open_none, .ident, .close_none, .r_bracket, .ident },
        },
    }) |row| {
        const way, const forwards, const source, const want = row;
        errdefer std.debug.print("{t} {s}\n", .{ way, source });
        const view = try tt.lex(a, symbols, source, .rust2021);
        for (@constCast(view.tokens.tags)) |*tag| tag.* = switch (tag.*) {
            .l_brace => .open_none,
            .r_brace => .close_none,
            else => |x| x,
        };
        const spans = try a.alloc(InputSpan, view.tokens.tags.len - 1);
        for (spans, view.tokens.tags[0..spans.len]) |*span, tag| {
            const id: b.Span = @fromBackingInt(@as(u32, if (forwards and tag == .open_none) 2 else 1));
            span.* = .{ .token = id, .entire = id };
        }
        var s = @import("server.zig").Server{ .a = a, .lists = a, .spans = &.{}, .unplaced = 2 };
        const groups = @import("groups.zig");
        var id = try groups.input(&s, try input(try a.alloc(u8, 4096), view, 0, spans));
        if (way == .rebuilt) {
            const request = try a.alloc(u8, 4096);
            var w = b.Writer{ .rest = request };
            try w.number(u8, @backingInt(@import("server.zig").Op.ts_into_trees));
            try w.handle(id);
            const trees = (try s.dispatch(request[0..5], try a.alloc(u8, 4096)))[1..];
            w = .{ .rest = request };
            try w.number(u8, @backingInt(@import("server.zig").Op.ts_concat_trees));
            try w.flag(true);
            const answer = try s.dispatch(try mem.concat(a, u8, &.{ request[0..2], trees }), try a.alloc(u8, 4096));
            id = @fromBackingInt(mem.readInt(u32, answer[1..5], .little));
        }
        const out = try tokens(
            a,
            symbols,
            try groups.encode(&s, try a.alloc(u8, 4096), try s.finish(id)),
            &.{ root, forward },
            root,
        );
        try t.expectEqualSlices(TokenTag, want, out.tags[0 .. out.tags.len - 1]);
    }
}

test "rust.host a macro crate is the writer of what its macros make" {
    const t = std.testing;
    const files = struct {
        const definition = "#[proc_macro] pub fn inspect() {}";
        const include =
            \\#[rustc_builtin_macro(include)] macro_rules! include { () => {} }
            \\include!("macros.bl");
        ;

        fn read(_: A, file: S) !S {
            if (mem.eql(u8, file, "macros.bl")) {
                return "macro_rules! declare { () => { " ++ definition ++ " } } declare!();";
            }
            return error.FileNotFound;
        }
    };
    for ([_]struct { edition: ids.Edition, file: S, source: S, blaze: bool }{
        .{ .edition = .rust2018, .file = "lib.rs", .source = files.definition, .blaze = false },
        .{ .edition = .rust2021, .file = "lib.bl", .source = files.definition, .blaze = true },
        .{ .edition = .rust2018, .file = "lib.rs", .source = files.include, .blaze = true },
    }) |maker| {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const symbols = try a.create(tt.Symbols);
        try symbols.init(a);
        const lib = try names.build(a, .{
            .symbols = symbols,
            .id = @fromBackingInt(0),
            .name = "lib",
            .file = maker.file,
            .source = maker.source,
            .read = files.read,
            .edition = maker.edition,
        });
        try t.expectEqual(0, lib.faults().len);
        const declarations = try macros.face(a, &lib);
        const face = try names.build(a, declarations.options(.{
            .symbols = symbols,
            .id = @fromBackingInt(1),
            .name = "lib",
            .file = maker.file,
            .read = files.read,
            .edition = maker.edition,
        }));
        try t.expectEqual(0, face.faults().len);
        for ([_]*const names.Crate{ &lib, &face }) |writer| {
            try expectWriter(a, writer, maker.blaze, maker.edition);
        }
    }
}

fn expectWriter(a: A, writer: *const names.Crate, blaze: bool, edition: ids.Edition) !void {
    const t = std.testing;
    const list = try macros.registered(a, writer);
    try t.expectEqual(1, list.len);
    const name = try writer.intern("inspect");
    try t.expectEqual(list[0].def, writer.lookup(writer.table.root, .macros, name).?.def);
    const deps = [_]names.Dependency{.{ .name = "lib", .crate = writer }};
    for ([_]bool{ false, true }) |caller_blaze| {
        const caller = try names.build(a, .{
            .symbols = writer.symbols,
            .id = @fromBackingInt(2),
            .name = "caller",
            .file = if (caller_blaze) "main.bl" else "main.rs",
            .source = "pub use lib::inspect;",
            .read = writer.options.read,
            .edition = .rust2024,
            .deps = &deps,
        });
        try t.expectEqual(0, caller.faults().len);
        try t.expectEqual(list[0].def, caller.lookup(caller.table.root, .macros, name).?.def);
        const got = siteOf(&caller, list[0], .{
            .context = .root,
            .span = .{ .buffer = @fromBackingInt(3), .token = 4 },
            .edition = caller.options.edition,
            .joint = true,
            .blaze_file = caller_blaze,
            .capture = .{ .variable = @fromBackingInt(1) },
        });
        try t.expectEqual(blaze, got.blaze_file);
        try t.expectEqual(edition, got.edition);
        try t.expectEqual(4, got.span.token);
        try t.expect(!got.joint);
        try t.expectEqual(.none, got.capture.variable);
    }
}

test "rust.host $crate keeps its macro, and a written crate has none" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const symbols = try a.create(tt.Symbols);
    try symbols.init(a);
    const root = Tokens.Origin{
        .context = .root,
        .edition = .rust2021,
        .blaze_file = false,
        .span = .{ .buffer = @fromBackingInt(0), .token = 0 },
    };
    var made = root;
    made.context = @fromBackingInt(7);
    made.blaze_file = true;
    made.provenance = .definition;
    made.span.token = 1;
    const word = try symbols.intern("crate");
    const view = try tt.index(
        a,
        symbols,
        .{
            .tags = &.{ .kw_crate, .kw_crate, .eof },
            .text = .{ .all = &.{ word, word, .empty } },
            .origin = .{ .loose = &.{ root, made, root } },
            .edition = .rust2021,
        },
        @fromBackingInt(0),
    );
    var storage: [256]u8 = undefined;
    const frame = try input(
        &storage,
        view,
        0,
        &.{ .{ .token = @fromBackingInt(1) }, .{ .token = @fromBackingInt(2) } },
    );
    const out = try tokens(a, symbols, frame, &.{ root, made }, root);
    try t.expectEqualSlices(TokenTag, view.tokens.tags, out.tags);
    for ([_]ids.Context{ .root, made.context }, out.origin.loose[0..2]) |context, origin| {
        try t.expectEqual(context, origin.context);
    }
    // A bare `crate` at the macro's own span is still the caller's.
    const plain = try b.encode(
        &storage,
        &.{.{ .ident = .{ .symbol = "crate", .prefix = .normal, .span = @fromBackingInt(2) } }},
    );
    try t.expectEqual(ids.Context.root, (try tokens(a, symbols, plain, &.{ root, made }, root)).origin.at(0).context);
    const unbound = try b.encode(
        &storage,
        &.{.{ .ident = .{ .symbol = dollar_crate, .prefix = .normal, .span = @fromBackingInt(1) } }},
    );
    try t.expectError(error.UnboundMacroCrate, tokens(a, symbols, unbound, &.{ root, made }, root));
    const both = try allOrigins(
        a,
        &.{ root, made },
        &.{
            .{ .place = @fromBackingInt(1), .end = @fromBackingInt(1), .context = @fromBackingInt(2) },
            .{ .place = @fromBackingInt(2), .end = @fromBackingInt(2), .context = @fromBackingInt(1) },
        },
    );
    try t.expectEqual(made.context, both[2].context);
    try t.expect(both[2].blaze_file);
    try t.expectEqual(root.span, both[2].span);
    try t.expectEqual(.source, both[2].provenance);
    try t.expect(both[2].followsSpan());
    try t.expectEqual(ids.Context.root, both[3].context);
    try t.expectEqual(made.span, both[3].span);
    try t.expectEqual(.definition, both[3].provenance);
    try t.expect(!both[3].followsSpan());
}

pub fn checkGenerated(a: A, frames: []const S) !void {
    const t = std.testing;
    const Fixture = struct {
        fn read(_: A, file: S) !S {
            return file;
        }
    };
    const syms = try a.create(tt.Symbols);
    try syms.init(a);
    const Tag = @import("../syntax/tree.zig").Tag;
    const rows = [_]struct { issue: u16, program: S, site: Tag, structs: usize }{
        .{
            .issue = 3377,
            .program = "#[derive(Emit)] pub struct Owner; pub fn get()->Generated { Generated }",
            .site = .attr,
            .structs = 2,
        },
        .{
            .issue = 3349,
            .program = "#[emit] pub struct Owner; pub fn get()->Generated { Generated }",
            .site = .attr,
            .structs = 1,
        },
        .{
            .issue = 4500,
            .program = "emit!(); pub fn get()->Generated { Generated }",
            .site = .item_macro_call,
            .structs = 1,
        },
    };
    for (rows, frames) |row, frame| {
        var opts = names.Options{
            .symbols = syms,
            .id = @fromBackingInt(0),
            .file = row.program,
            .name = "caller",
            .read = Fixture.read,
            .edition = .rust2021,
        };
        const before = try names.build(a, opts);
        const tree = before.ast(@fromBackingInt(0));
        const index = for (0..tree.len()) |i| {
            if (tree.tag(@fromBackingInt(@as(u32, @intCast(i)))) == row.site) break i;
        } else return error.MissingMacroCall;
        const call = @import("../names/defs.zig").Place{
            .buffer = @fromBackingInt(0),
            .node = @fromBackingInt(@as(u32, @intCast(index))),
        };
        const origin = before.view(call.buffer).origin(@backingInt(tree.token(call.node)));
        opts.outputs = &.{.{ .call = call, .tokens = try tokens(a, syms, frame, &.{origin}, origin) }};
        const after = try names.build(a, opts);
        errdefer std.debug.print("issue {d} {any}\n", .{ row.issue, after.faults() });
        try t.expectEqual(0, after.faults().len);
        try t.expectEqual(
            row.structs,
            mem.countScalar(@import("../names/defs.zig").Kind, after.rows.items(.kind), .struct_),
        );
    }
}

pub const InputSpan = struct {
    token: b.Span,
    entire: ?b.Span = null,
};

/// Write a half-open token range. The caller supplies the entire group
/// span separately because neither delimiter carries its hygiene.
pub fn input(storage: []u8, view: tt.View, start: u32, spans: []const InputSpan) !S {
    if (start >= view.tokens.tags.len or spans.len > view.tokens.tags.len - 1 - start) return error.InvalidMacroRange;
    if (spans.len > 4_000_000) return error.MacroTokenBudgetExceeded;
    const Level = struct { close: u32, offset: usize, first: u32 };
    var levels: [@import("../nesting.zig").limit]Level = undefined;
    var depth: usize = 0;
    var w = b.Writer{ .rest = storage };
    try w.number(u64, 0);
    var count: u32 = 0;
    for (spans, 0..) |span, n| {
        const i = start + @as(u32, @intCast(n));
        if (depth > 0 and levels[depth - 1].close == i) {
            depth -= 1;
            const level = levels[depth];
            if (count > level.first) mem.writeInt(u32, storage[level.offset..][0..4], count - level.first, .little);
            continue;
        }
        const tag = view.tokens.tags[i];
        if (count >= 2_000_000) return error.MacroTokenBudgetExceeded;
        count += 1;
        if (view.mate(i) != i) {
            const close = view.mate(i);
            if (close < i or close - start >= spans.len) return error.InvalidMacroRange;
            if (depth >= levels.len) return error.MacroGroupDepth;
            levels[depth] = .{ .close = close, .offset = storage.len - w.rest.len + 3, .first = count };
            depth += 1;
            try w.tree(.{ .group = .{
                .delimiter = switch (tag) {
                    .l_paren => .paren,
                    .l_brace => .brace,
                    .l_bracket => .bracket,
                    .open_none => .fragment,
                    else => return error.InvalidMacroRange,
                },
                .stream = if (close == i + 1) null else @fromBackingInt(1),
                .open = span.token,
                .close = spans[close - start].token,
                .entire = span.entire orelse return error.MissingMacroGroupSpan,
            } });
            continue;
        }
        const word = view.word(i);
        if (tt.ident(tag)) {
            const bound = tag == .kw_crate and view.tokens.context(i) != .root;
            try w.tree(.{ .ident = .{
                .symbol = if (bound) dollar_crate else word,
                .prefix = if (tag == .raw_ident) .raw else .normal,
                .span = span.token,
            } });
        } else if (tag == .lifetime) {
            if (word.len < 2 or word[0] != '\'') return error.InvalidMacroLifetime;
            const raw = mem.startsWith(u8, word, "'r#");
            try w.tree(.{ .punct = .{ .ch = '\'', .joint = true, .span = span.token } });
            try w.tree(.{ .ident = .{
                .symbol = word[if (raw) @as(usize, 3) else 1..],
                .prefix = if (raw) .raw else .normal,
                .span = span.token,
            } });
            count += 1;
        } else if (@backingInt(tag) >= @backingInt(TokenTag.comma) and
            @backingInt(tag) <= @backingInt(TokenTag.caret_eq))
        {
            if (word.len == 0 or word.len > 3) return error.InvalidBridgePunctuation;
            for (word, 0..) |ch, j| {
                try w.tree(.{ .punct = .{
                    .ch = ch,
                    .joint = j + 1 < word.len or (n + 1 < spans.len and view.origin(i).joint),
                    .span = span.token,
                } });
            }
            count += @intCast(word.len - 1);
        } else if (@backingInt(tag) >= @backingInt(TokenTag.int_lit) and
            @backingInt(tag) <= @backingInt(TokenTag.raw_c_str_lit))
        {
            try w.tree(.{ .literal = try @import("text.zig").literal(word, span.token) });
        } else return error.UnsupportedMacroInputToken;
    }
    if (depth != 0) return error.InvalidMacroRange;
    if (count > 2_000_000) return error.MacroTokenBudgetExceeded;
    mem.writeInt(u64, storage[0..8], count, .little);
    return storage[0 .. storage.len - w.rest.len];
}

pub fn fixtureInput(a: A, source: S) !S {
    const symbols = try a.create(tt.Symbols);
    try symbols.init(a);
    const view = try tt.lex(a, symbols, source, .rust2021);
    const one: b.Span = @fromBackingInt(1);
    const spans = try a.alloc(InputSpan, view.tokens.tags.len - 1);
    @memset(spans, .{ .token = one, .entire = one });
    return input(try a.alloc(u8, 4096), view, 0, spans);
}

test "rust.host compiler token ranges round trip groups, suffixes, lifetimes and raw names" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const symbols = try a.create(tt.Symbols);
    try symbols.init(a);
    const source = "(r#match::item('a, [1.0e-3f64,0x1_au32]))";
    const view = try tt.lex(a, symbols, source, .rust2021);
    const n = view.tokens.tags.len - 1;
    const spans = try a.alloc(InputSpan, n);
    const origins = try a.alloc(Tokens.Origin, n);
    for (spans, origins, 0..) |*span, *origin, i| {
        const token: u32 = @intCast(i);
        span.* = .{ .token = @fromBackingInt(token + 1), .entire = @fromBackingInt(token + 1) };
        origin.* = view.origin(token);
        origin.capture.variable = @fromBackingInt(@as(u26, @intCast(i + 1)));
    }
    var storage: [2048]u8 = undefined;
    try t.expectError(error.InvalidMacroRange, input(&storage, view, 0, spans[0 .. n - 1]));
    try t.expectError(error.InvalidMacroRange, input(&storage, view, 1, spans[1..]));
    const frame = try input(&storage, view, 0, spans);
    const out = try tokens(a, symbols, frame, origins, origins[0]);
    try t.expectEqualSlices(TokenTag, view.tokens.tags, out.tags);
    for (origins, 0..) |want, i| {
        const got = out.origin.at(i);
        try t.expectEqualDeep(want.span, got.span);
        try t.expectEqual(want.capture.variable, got.capture.variable);
        try t.expectEqualStrings(symbols.get(view.tokens.text.at(i)), symbols.get(out.text.at(i)));
    }
}
