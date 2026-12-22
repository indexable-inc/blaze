//! Validate a worker frame before publishing it to names. Handles are
//! expansion-local and index only the caller-supplied origin table.
const std = @import("std");
const b = @import("bridge.zig");
const tt = @import("../names/tt.zig");
const names = @import("../names/crate.zig");
const Tokens = @import("../syntax/tokens.zig").Tokens;
const ids = @import("../ids.zig");
const A = std.mem.Allocator;
const S = []const u8;

const TokenTag = @import("../syntax/tokens.zig").Tag;
const scan = @import("../../front/lex_scan.zig");
const Index = scan.Scanner(.index);

fn originFor(spans: []const Tokens.Origin, span: b.Span) !Tokens.Origin {
    const id = @backingInt(span);
    if (id == 0 or id > spans.len) return error.UnknownBridgeSpan;
    var origin = spans[id - 1];
    origin.joint = false;
    return origin;
}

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
        if (token.end != buf.items.len or @backingInt(token.tag) != @backingInt(spec.tag)) return error.InvalidMacroLiteral;
    }
    if (value.suffix) |suffix| {
        _ = try identifier(suffix);
        try buf.appendSlice(a, suffix);
    }
    if (spec.delimiter == 0) {
        const token = scan.Scanner(.parser).nextToken(false, buf.items);
        if (token.end != buf.items.len or @backingInt(token.tag) != @backingInt(spec.tag)) return error.InvalidMacroLiteral;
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
    const origins = try a.alloc(Tokens.Origin, 2 * count + 1);
    const tags = try a.alloc(TokenTag, 2 * count + 1);
    const text = try a.alloc(ids.Symbol, 2 * count + 1);
    var scratch: std.ArrayList(u8) = .empty;
    defer scratch.deinit(a);
    var consumed: usize = 0;
    var written: usize = 0;
    while (true) : (written += 1) {
        while (try stack.pop(consumed)) |end| {
            origins[written] = try originFor(spans, end.close);
            tags[written] = switch (end.delimiter) {
                .paren => .r_paren,
                .brace => .r_brace,
                .bracket => .r_bracket,
                .none => .close_none,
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
                origins[written] = try originFor(spans, v.span);
                const tag = try identifier(v.symbol);
                tags[written] = switch (v.prefix) {
                    .normal => tag,
                    .raw => .raw_ident,
                    .forced_keyword => return error.UnsupportedForcedKeyword,
                };
                text[written] = try symbols.intern(v.symbol);
            },
            .literal => |v| {
                origins[written] = try originFor(spans, v.span);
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
                    origins[written] = first;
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
                origins[written] = first;
                tags[written] = @fromBackingInt(@backingInt(tok.tag));
                text[written] = .empty;
            },
            .group => |g| {
                try stack.push(g, consumed, count);
                origins[written] = try originFor(spans, g.open);
                tags[written] = switch (g.delimiter) {
                    .paren => .l_paren,
                    .brace => .l_brace,
                    .bracket => .l_bracket,
                    .none => .open_none,
                };
                text[written] = .empty;
            },
        }
    }
    if (r.rest.len != 0) return error.TrailingBridgeData;
    origins[written] = call;
    tags[written] = .eof;
    text[written] = .empty;
    return .{ .tags = tags[0 .. written + 1], .text = text[0 .. written + 1], .origin = origins[0 .. written + 1], .edition = call.edition };
}

test "rust.host literal spellings and joint operator origins" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const symbols = try a.create(tt.Symbols);
    try symbols.init(a);
    const origin = Tokens.Origin{ .context = .root, .edition = .rust2021, .span = .{ .buffer = @fromBackingInt(0), .token = 34 } };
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
        const frame = try b.encode(&bytes, &.{.{ .literal = .{ .kind = case[0], .symbol = case[1], .suffix = null, .span = id } }});
        const out = try tokens(a, symbols, frame, &.{origin}, origin);
        try t.expectEqualStrings(case[2], symbols.get(out.text[0]));
        try t.expectEqualDeep(origin, out.origin.?[0]);
    }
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
    try t.expectEqualStrings("'a", symbols.get(out.text[3]));
    try t.expect(out.origin.?[1].joint and !out.origin.?[0].joint);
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
        .{ .issue = 3377, .program = "#[derive(Emit)] pub struct Owner; pub fn get()->Generated { Generated }", .site = .attr, .structs = 2 },
        .{ .issue = 3349, .program = "#[emit] pub struct Owner; pub fn get()->Generated { Generated }", .site = .attr, .structs = 1 },
        .{ .issue = 4500, .program = "emit!(); pub fn get()->Generated { Generated }", .site = .item_macro_call, .structs = 1 },
    };
    for (rows, frames) |row, frame| {
        var opts = names.Options{ .symbols = syms, .id = @fromBackingInt(0), .file = row.program, .name = "caller", .read = Fixture.read, .edition = .rust2021 };
        const before = try names.build(a, opts);
        const tree = before.ast(@fromBackingInt(0));
        const index = std.mem.findScalar(Tag, tree.rows.items(.tag), row.site) orelse return error.MissingMacroCall;
        const call = @import("../names/defs.zig").Place{ .buffer = @fromBackingInt(0), .node = @fromBackingInt(@as(u32, @intCast(index))) };
        const origin = before.view(call.buffer).origin(@backingInt(tree.token(call.node)));
        opts.outputs = &.{.{ .call = call, .tokens = try tokens(a, syms, frame, &.{origin}, origin) }};
        const after = try names.build(a, opts);
        errdefer std.debug.print("issue {d} {any}\n", .{ row.issue, after.faults() });
        try t.expectEqual(0, after.faults().len);
        try t.expectEqual(row.structs, std.mem.countScalar(@import("../names/defs.zig").Kind, after.rows.items(.kind), .struct_));
    }
}
