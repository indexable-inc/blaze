//! Source-level Rust bodies. No expansion, name resolution, or evaluation of target cfgs.
const std = @import("std");
const lexer = @import("rust_lexer").lexer;
const functions = @import("jank_functions.zig");
const Tag = lexer.TokenTag;
const Function = functions.Function;
const S = []const u8;

const Mark = struct {
    line: u32,
    mate: usize = 0,
    body: usize = 0,
    skip: usize = 0,
    macro_end: usize = 0,
};

fn delimiters(tmp: std.mem.Allocator, src: S, lexed: *const lexer.LexResult) ![]Mark {
    const tags = lexed.tokens.items(.tag);
    const marks = try tmp.alloc(Mark, tags.len);
    var stack: std.ArrayList(usize) = .empty;
    var offset: usize = 0;
    var line: u32 = 1;
    for (tags, lexed.tokens.items(.start), 0..) |tag, start, i| {
        line += @intCast(std.mem.countScalar(u8, src[offset..start], '\n'));
        offset = start;
        marks[i] = .{ .line = line };
        if (tag == .l_brace or tag == .l_paren or tag == .l_bracket) {
            try stack.append(tmp, i);
        } else if (tag == .r_brace or tag == .r_paren or tag == .r_bracket) {
            const left = stack.pop() orelse return error.InvalidRust;
            if ((tag == .r_brace and tags[left] != .l_brace) or
                (tag == .r_paren and tags[left] != .l_paren) or
                (tag == .r_bracket and tags[left] != .l_bracket)) return error.InvalidRust;
            marks[left].mate = i;
            marks[i].mate = left;
        }
    }
    if (stack.items.len != 0) return error.InvalidRust;
    return marks;
}

// Const expressions inside generic arguments and array lengths can contain braces.
fn bodyStart(tags: []const Tag, marks: []const Mark, start: usize) ?usize {
    var i = start;
    var angle: usize = 0;
    while (i < tags.len) : (i += 1) {
        const t = tags[i];
        if (t == .semi or t == .r_brace) break;
        if (t == .l_brace and angle == 0 and !(tags[i - 1] == .bang and tags[i - 2].isIdentLike())) return i;
        if (t == .lt or t == .shl) angle += if (t == .lt) @as(usize, 1) else 2;
        if (t == .gt or t == .shr) angle -|= if (t == .gt) @as(usize, 1) else 2;
        if (marks[i].mate > i) i = marks[i].mate;
    }
    return null;
}

fn testAttribute(src: S, lexed: *const lexer.LexResult, open: usize, close: usize) bool {
    const tags = lexed.tokens.items(.tag);
    if (close == open + 5 and std.mem.eql(u8, lexed.slice(src, open + 1), "cfg") and
        tags[open + 2] == .l_paren and std.mem.eql(u8, lexed.slice(src, open + 3), "test")) return true;
    var i = open + 1;
    while (i + 1 < close and tags[i + 1] == .colon_colon) i += 2;
    return i < close and std.mem.eql(u8, lexed.slice(src, i), "test");
}

fn items(src: S, lexed: *const lexer.LexResult, marks: []Mark) void {
    const tags = lexed.tokens.items(.tag);
    var excluded = false;
    var i: usize = 0;
    while (i + 1 < tags.len) : (i += 1) {
        const tag = tags[i];
        if (tag == .pound) {
            const inner = tags[i + 1] == .bang;
            const open = i + 1 + @as(usize, @intFromBool(inner));
            if (open >= tags.len or tags[open] != .l_bracket) continue;
            const close = marks[open].mate;
            if (testAttribute(src, lexed, open, close)) {
                if (inner) {
                    var end = close + 1;
                    while (end < tags.len and tags[end] != .r_brace) : (end += 1) end = @max(end, marks[end].mate);
                    marks[i].skip = end - 1;
                    i = end - 1;
                    continue;
                }
                excluded = true;
            }
            marks[i].skip = close;
            i = close;
            continue;
        }
        if (tag == .bang and i > 0 and tags[i - 1].isIdentLike()) {
            const rules = tags[i - 1] == .kw_macro_rules;
            const open = i + 1 + @as(usize, @intFromBool(rules));
            if (open < tags.len and marks[open].mate > open) {
                const close = marks[open].mate;
                // Keep invocation arguments in the fingerprint, never score their DSL.
                if (rules) marks[i - 1].skip = close else marks[open].macro_end = close;
                i = close;
                excluded = false;
                continue;
            }
        }
        if ((tag == .kw_fn and tags[i + 1].isIdentLike()) or
            (excluded and (tag == .kw_mod or tag == .kw_impl or tag == .kw_trait)))
        {
            if (bodyStart(tags, marks, i + 1)) |open| {
                marks[i].skip = marks[open].mate;
                if (!excluded) marks[i].body = open;
                i = if (excluded) marks[i].skip else open;
            }
            excluded = false;
        } else if (tag == .semi or tag == .l_brace or tag == .r_brace or tag == .comma) excluded = false;
    }
}

// Prefix || starts a closure and prefix && borrows twice.
fn canEndExpression(t: Tag) bool {
    return t.isIdentLike() or t == .kw_self or t == .kw_true or t == .kw_false or
        t == .r_paren or t == .r_bracket or t == .r_brace or t == .question or
        (@backingInt(t) >= @backingInt(Tag.int_lit) and @backingInt(t) <= @backingInt(Tag.raw_c_str_lit));
}

pub fn extract(a: std.mem.Allocator, path: S, source: [:0]const u8, out: *std.ArrayList(Function)) !void {
    if (source.len >= std.math.maxInt(u32)) return error.SourceTooLarge;
    var scratch = std.heap.ArenaAllocator.init(std.heap.page_allocator);
    defer scratch.deinit();
    const tmp = scratch.allocator();
    const lexed = try lexer.lex(tmp, source);
    if (lexed.invalid_count != 0) return error.InvalidRust;
    const tags = lexed.tokens.items(.tag);
    const marks = try delimiters(tmp, source, &lexed);
    items(source, &lexed, marks);
    var builder: functions.Builder = .{};
    for (marks, 0..) |mark, index| {
        if (mark.body == 0) continue;
        var f = Function{
            .path = path,
            .name = lexed.slice(source, index + 1),
            .line = mark.line,
            .end = marks[mark.skip].line,
            .tokens = &.{},
            .branches = 0,
            .depth = 0,
        };
        builder.clear();
        var score: functions.Score = .{};
        var macro_end: usize = 0;
        var i = mark.body + 1;
        while (i < mark.skip) : (i += 1) {
            if (marks[i].skip != 0) {
                i = marks[i].skip;
                continue;
            }
            macro_end = @max(macro_end, marks[i].macro_end);
            const t = tags[i];
            const line = marks[i].line;
            const text = lexed.slice(source, i);
            const local = t.isIdentLike() and tags[i - 1] != .dot and tags[i - 1] != .colon_colon and
                tags[i + 1] != .colon and tags[i + 1] != .bang and !std.mem.eql(u8, text, "_");
            try builder.add(tmp, text, local, line);
            if (i <= macro_end) continue;
            if (t == .kw_if or t == .kw_for or t == .kw_while or t == .kw_loop or t == .kw_match) {
                score.step(if (t == .kw_if and tags[i - 1] == .kw_else) .alternative else .decision, line);
            } else if ((t == .amp_amp or t == .pipe_pipe) and canEndExpression(tags[i - 1])) {
                score.step(.chain, line);
            } else if (t == .l_brace) {
                score.step(.open, line);
            } else if (t == .r_brace) {
                score.step(.close, line);
            }
        }
        score.finish(&f);
        try builder.finish(a, &f);
        try out.append(a, f);
    }
}

test "jank Rust separates methods and nested functions from macros and tests" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var list: std.ArrayList(Function) = .empty;
    try extract(arena.allocator(), "demo.rs",
        \\trait T { fn required(&self); }
        \\macro_rules! m { () => { fn ghost() {} }; }
        \\#[cfg(test)] mod tests { fn helper() {} }
        \\#[tokio::test] async fn test_it() {}
        \\impl T for S {
        \\    fn required(&self) {
        \\        fn inner() { loop { if ready { break; } } }
        \\        quote! { fn ghost() { if ready {} } }
        \\        let _ = r#"fn ghost() { }"#; /* /* } */ { */
        \\        let ok = || ready; if ok() { inner() }
        \\    }
        \\}
        \\fn fail() -> ! { panic!() }
        \\#[cfg(test)] impl<T, U> Pair<T,U> { fn helper() {} }
    , &list);
    const fs = list.items;
    try std.testing.expectEqual(3, fs.len);
    try std.testing.expectEqualStrings("required", fs[0].name);
    try std.testing.expectEqual(6, fs[0].line);
    try std.testing.expectEqual(11, fs[0].end);
    try std.testing.expectEqual(1, fs[0].complexity);
    try std.testing.expectEqual(10, fs[0].peak_line);
    try std.testing.expectEqualStrings("inner", fs[1].name);
    try std.testing.expectEqual(3, fs[1].complexity);
    try std.testing.expectEqualStrings("fail", fs[2].name);
}

test "jank Rust keeps fields, repeated names and literals in comparable bodies" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var list: std.ArrayList(Function) = .empty;
    try extract(arena.allocator(), "demo.rs",
        \\fn a(x: T) -> A<{2+3}> { x.size + x.size + 1 }
        \\fn b(y: T) -> i32 { y.size + y.size + 1 }
        \\fn c(x: T) -> i32 { x.size + x.len + 1 }
        \\fn d(y: T) -> i32 { y.size + x.size + 1 }
        \\fn e(x: T) -> i32 { x.size + x.size + 2 }
    , &list);
    const fs = list.items;
    try std.testing.expectEqual(5, fs.len);
    try std.testing.expectEqualSlices(u64, fs[0].tokens, fs[1].tokens);
    for (fs[2..]) |f| try std.testing.expect(!std.mem.eql(u64, fs[0].tokens, f.tokens));
    try std.testing.expectError(error.InvalidRust, extract(arena.allocator(), "broken.rs", "fn f() { ]", &list));
}
