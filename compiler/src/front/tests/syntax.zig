const std = @import("std");
const testing = std.testing;
const lexer = @import("../lexer.zig");
const parser = @import("../parser/mod.zig");
const manifest = @import("../manifest.zig");
const macro = @import("../macro/mod.zig");

pub fn soaLayout() !void {
    try testing.expectEqual(@as(usize, 9), lexer.bytes_per_token);
    try testing.expectEqual(@as(usize, 13), parser.bytes_per_node);

    const gpa = testing.allocator;
    const src =
        \\#![no_std]
        \\/* outer /* nested */ comment */
        \\/// doc comment
        \\pub unsafe extern "C" fn demo<'a, 'static>(x: &'a mut [u8], r#type: usize) -> bool {
        \\    let raw = r##"hello "world" # not end"##;
        \\    let bytes = br#"abc"#;
        \\    let ch = '\'';
        \\    let n = 1_000usize + 0xFF_u64 as usize;
        \\    let r = 0..=10;
        \\    let f = 3.14e-2f64;
        \\    raw.len() > 0 && bytes.len() == 3 && ch == '\'' && n > 0 && r.contains(&1) && f > 0.0
        \\}
    ;

    var lexed = try lexer.lex(gpa, src);
    defer lexed.deinit(gpa);
    try testing.expectEqual(@as(u32, 0), lexed.invalid_count);
    try testing.expectEqual(@as(u32, 1), lexed.doc_comment_count);

    var ast = try parser.parse(gpa, src, &lexed.tokens);
    defer ast.deinit(gpa);
    try testing.expect(ast.summary.has_no_std);
    try testing.expect(!ast.summary.has_no_core);
    try testing.expectEqual(@as(u32, 1), ast.summary.unsafe_count);
    try testing.expectEqual(@as(u32, 1), ast.summary.extern_count);
    try testing.expectEqual(@as(u32, 1), ast.summary.fn_count);
    try testing.expectEqual(@as(u32, 0), ast.summary.error_count);
}

pub fn lexerAndCastEdges() !void {
    const gpa = testing.allocator;

    // Truncated escape char literal and truncated UTF-8 lifetime must never OOB.
    const eof_cases = [_][]const u8{ "'\\", "b'\\", "'\xF0" };
    for (eof_cases) |src| {
        var lexed = try lexer.lex(gpa, src);
        defer lexed.deinit(gpa);
        try testing.expect(lexed.tokens.len >= 1);
    }

    // `x as usize + y` and `x as &i32 + y` must parse `+ y` as binary add (not trait bound!).
    const edge_rs =
        \\fn edge(x: u32, y: usize) -> usize {
        \\    for _i in 0.. {
        \\        break;
        \\    }
        \\    let _ = x as &i32 + y;
        \\    x as usize + y
        \\}
    ;
    var lexed = try lexer.lex(gpa, edge_rs);
    defer lexed.deinit(gpa);
    var ast = try parser.parse(gpa, edge_rs, &lexed.tokens);
    defer ast.deinit(gpa);
    try testing.expectEqual(@as(u32, 0), ast.summary.error_count);
    try testing.expectEqual(@as(u32, 1), ast.summary.fn_count);
    var bin_count: usize = 0;
    for (ast.nodes.items(.tag)) |t| {
        if (t == .expr_binary) bin_count += 1;
    }
    try testing.expectEqual(@as(usize, 2), bin_count);

    // `[target.dependencies]` (degenerate header) and dotted `serde.workspace = true` must parse safely.
    const edge_toml =
        \\[package]
        \\name = "edge"
        \\version = "0.1.0"
        \\
        \\[target.dependencies]
        \\ignored = "1"
        \\
        \\[dependencies]
        \\serde.workspace = true
        \\serde.optional = true
    ;
    var m = try manifest.parse(gpa, edge_toml);
    defer m.deinit(gpa);
    const serde = m.findDependency("serde").?;
    try testing.expect(serde.workspace);
    try testing.expect(serde.optional);
}

pub fn functionAttributes() !void {
    const gpa = testing.allocator;
    const src =
        \\#[cfg(test)] #[test] #[should_panic] #[ignore] fn first() {}
        \\#[core::prelude::v1::test] #[should_panic(expected = "oops")] #[ignore = "slow"] fn second() {}
        \\#[other(test)] fn helper() {}
    ;
    var lexed = try lexer.lex(gpa, src);
    defer lexed.deinit(gpa);
    var ast = try parser.parse(gpa, src, &lexed.tokens);
    defer ast.deinit(gpa);
    const items = ast.rootItems();
    try testing.expectEqual(3, items.len);
    for (items, 0..) |node, i| {
        try testing.expectEqual(i == 0, ast.cfg_test_nodes.contains(node));
        try testing.expectEqual(i < 2, ast.test_nodes.contains(node));
        try testing.expectEqual(i < 2, ast.should_panic_nodes.contains(node));
        try testing.expectEqual(i < 2, ast.ignore_nodes.contains(node));
    }
}

pub fn argumentIndices() !void {
    const gpa = testing.allocator;
    const src = "assert_eq!(f(1, 2), 3,); vec![0; 4]";
    var lexed = try lexer.lex(gpa, src);
    defer lexed.deinit(gpa);
    var args = try parser.parseExprsFromTokens(gpa, src, &lexed.tokens, 3, 12, &.{});
    defer args.deinit(gpa);
    try testing.expect(!args.is_repeat);
    try testing.expectEqual(2, args.args.items.len);
    try testing.expectEqualStrings("3", lexed.slice(src, args.ast.nodes.items(.main_tok)[args.args.items[1]]));
    var repeat = try parser.parseExprsFromTokens(gpa, src, &lexed.tokens, 17, 20, &.{});
    defer repeat.deinit(gpa);
    try testing.expect(repeat.is_repeat);
    try testing.expectEqual(2, repeat.args.items.len);
    try testing.expectEqualStrings("4", lexed.slice(src, repeat.ast.nodes.items(.main_tok)[repeat.args.items[1]]));
}

pub fn lazyElements() !void {
    const gpa = testing.allocator;
    const src =
        \\fn f() { vec![#[cfg(feature = "x")] #[allow(unused)] 1, #[cfg(test)] 2] }
    ;
    var lexed = try lexer.lex(gpa, src);
    defer lexed.deinit(gpa);
    var features = [_][]const u8{"x"};
    var ast = try parser.parseWithCfg(gpa, src, &lexed.tokens, &.{ .features = &features });
    defer ast.deinit(gpa);
    features[0] = "y";
    for (ast.nodes.items(.tag), 0..) |tag, i| {
        if (tag != .expr_macro_call) continue;
        const start = ast.nodes.items(.main_tok)[i] + 3;
        const end = ast.nodes.items(.rhs)[i] - 1;
        var parsed = try parser.parseExprsFromTokens(gpa, src, &lexed.tokens, start, end, &ast.cfg_env);
        defer parsed.deinit(gpa);
        try testing.expectEqual(1, parsed.args.items.len);
        try testing.expectEqualStrings("1", lexed.slice(src, parsed.ast.nodes.items(.main_tok)[parsed.args.items[0]]));
        return;
    }
    return error.MissingMacro;
}

pub fn bindingFlags() !void {
    const gpa = testing.allocator;
    const src = "fn f() { let x @ pat = a; let ref mut x @ pat = b; let x: Option<i32>= None; }";
    var lexed = try lexer.lex(gpa, src);
    defer lexed.deinit(gpa);
    var ast = try parser.parse(gpa, src, &lexed.tokens);
    defer ast.deinit(gpa);
    try testing.expectEqual(0, ast.summary.error_count);
    const body = ast.fnInfo(ast.rootItems()[0]).body;
    const lhs = ast.nodes.items(.lhs);
    const rhs = ast.nodes.items(.rhs);
    const toks = ast.nodes.items(.main_tok);
    const stmts = ast.extra_data.items[lhs[body]..rhs[body]];
    try testing.expectEqual(3, stmts.len);
    for (stmts[0..2], [_]u32{ 0, 3 }) |stmt, flags| {
        const pat = ast.letInfo(stmt).pat;
        try testing.expectEqual(.pat_ident, ast.nodes.items(.tag)[pat]);
        try testing.expectEqualStrings("x", lexed.slice(src, toks[pat]));
        try testing.expectEqual(flags, rhs[pat]);
        try testing.expect(lhs[pat] != parser.null_node);
        try testing.expectEqualStrings("pat", lexed.slice(src, toks[lhs[pat]]));
    }
    const info = ast.letInfo(stmts[2]);
    try testing.expectEqual(.ty_path, ast.nodes.items(.tag)[info.ty]);
    try testing.expectEqualStrings("Option", lexed.slice(src, toks[info.ty]));
    try testing.expectEqualStrings("i32", lexed.slice(src, toks[info.ty] + 2));
    try testing.expectEqual(.expr_path, ast.nodes.items(.tag)[info.init_expr]);
    try testing.expectEqualStrings("None", lexed.slice(src, toks[info.init_expr]));
}

pub fn blockOperators() !void {
    const gpa = testing.allocator;
    const src = "fn f() { if c { 10 } else { 20 } - 5 } fn g() { match x { _ => 10 } + 1 } fn h() { if c { x = 1; } &[] }";
    var lexed = try lexer.lex(gpa, src);
    defer lexed.deinit(gpa);
    var ast = try parser.parse(gpa, src, &lexed.tokens);
    defer ast.deinit(gpa);
    try testing.expectEqual(0, ast.summary.error_count);
    const lhs = ast.nodes.items(.lhs);
    const tags = ast.nodes.items(.tag);
    try testing.expectEqual(3, ast.rootItems().len);
    for (ast.rootItems()[0..2], [_]parser.NodeTag{ .expr_if, .expr_match }) |item, expected| {
        const body = ast.fnInfo(item).body;
        const stmts = ast.extra_data.items[lhs[body]..ast.nodes.items(.rhs)[body]];
        try testing.expectEqual(1, stmts.len);
        try testing.expectEqual(.stmt_expr, tags[stmts[0]]);
        const expr = lhs[stmts[0]];
        try testing.expectEqual(.expr_binary, tags[expr]);
        try testing.expectEqual(expected, tags[lhs[expr]]);
    }
    // Single-line unit `if` without `else` (as produced by macro expansion) must NOT swallow `&[]` as bitwise AND.
    const h_body = ast.fnInfo(ast.rootItems()[2]).body;
    const h_stmts = ast.extra_data.items[lhs[h_body]..ast.nodes.items(.rhs)[h_body]];
    try testing.expectEqual(2, h_stmts.len);
    try testing.expectEqual(.expr_if, tags[lhs[h_stmts[0]]]);
    try testing.expectEqual(.expr_unary, tags[lhs[h_stmts[1]]]);
}

pub fn foreignQualifiers() !void {
    const src =
        \\unsafe extern "C" { pub safe fn get() -> i32; pub safe static ID: i32; }
        \\unsafe extern "C" fn log(n: i32, mut args: ...) {}
    ;
    const gpa = testing.allocator;
    var lexed = try lexer.lex(gpa, src);
    defer lexed.deinit(gpa);
    var ast = try parser.parse(gpa, src, &lexed.tokens);
    defer ast.deinit(gpa);
    try testing.expectEqual(0, ast.summary.error_count);
    try testing.expectEqual(2, ast.summary.fn_count);
    try testing.expectEqual(2, ast.rootItems().len);
}

pub fn nestedProjections() !void {
    const src =
        \\pub const trait A { final fn f(); }
        \\const impl A for u8 { fn f() {} }
        \\impl ! {}
        \\trait Thin = Sized;
        \\const unsafe fn f(g: impl for<'a> [const] Fn(&'a u8) + [const] Copy) {
        \\    let a = #[cold] const move |x| x;
        \\    let b = const || 1;
        \\    let c = <<T as A>::B as C>::D;
        \\}
        \\type X = Option<<T as A>::B>;
        \\type Y = <<T as A>::B as C>::D;
        \\const extern "C" fn end() {}
    ;
    const gpa = testing.allocator;
    var lexed = try lexer.lex(gpa, src);
    defer lexed.deinit(gpa);
    var ast = try parser.parse(gpa, src, &lexed.tokens);
    defer ast.deinit(gpa);
    try testing.expectEqual(0, ast.summary.error_count);
    try testing.expectEqual(8, ast.rootItems().len);
    try testing.expectEqual(2, ast.summary.impl_count);
}

pub fn localMacros() !void {
    const src = "fn f() { macro local($x:expr) { $x } let a = g::<<T as A>::B>; let b = 1 as u32 << n; }";
    const gpa = testing.allocator;
    var lexed = try lexer.lex(gpa, src);
    defer lexed.deinit(gpa);
    var ast = try parser.parse(gpa, src, &lexed.tokens);
    defer ast.deinit(gpa);
    try testing.expectEqual(0, ast.summary.error_count);
    try testing.expectEqual(1, ast.summary.macro_def_count);
}

pub fn scopedBindings() !void {
    const src =
        \\trait T { fn run() using out: &Out, cx: &Cx; }
        \\fn f<T>() -> Result<(), E> using alloc: Alloc<'_> where T: Copy {
        \\    with alloc = handle { work(); }
        \\    with alloc = heap.alloc() { work() }?;
        \\    Ok(())
        \\}
        \\fn with(using: usize) -> usize { using }
    ;
    const gpa = testing.allocator;
    var lexed = try lexer.lex(gpa, src);
    defer lexed.deinit(gpa);
    var ast = try parser.parse(gpa, src, &lexed.tokens);
    defer ast.deinit(gpa);
    try testing.expectEqual(0, ast.summary.error_count);
    try testing.expectEqual(3, ast.rootItems().len);
}

pub fn pureFunctions() !void {
    const src =
        \\type Compute = pure fn(&i64) -> i64;
        \\pure fn parity(value: &i64) -> i64 { *value % 2 }
        \\fn fixed<'a, const N: usize>() -> Result<impl Iterator<Item = [u8; N]> + 'a, E> { todo!() }
    ;
    const gpa = testing.allocator;
    var lexed = try lexer.lex(gpa, src);
    defer lexed.deinit(gpa);
    var ast = try parser.parse(gpa, src, &lexed.tokens);
    defer ast.deinit(gpa);
    try testing.expectEqual(0, ast.summary.error_count);
    try testing.expectEqual(3, ast.rootItems().len);
    try testing.expectEqual(2, ast.summary.fn_count);
}

pub fn constPredicates() !void {
    const src =
        \\unsafe impl<T: ?Sized> Flat for T where const { is_flat::<T>() } {}
        \\fn split<T, const N: usize>() where T: Copy, const { N >= 1 }, const { N < 8 }, {}
        \\struct S<T> where const { check::<T>() }, T: Copy { value: T }
        \\enum E<T> where T: Copy, const { check::<T>() } { Value(T) }
        \\trait A<T> where const { { true } }, T: Copy { fn f(); }
        \\type Alias<T> where T: Copy, const { check::<T>() } = S<T>;
    ;
    const gpa = testing.allocator;
    var lexed = try lexer.lex(gpa, src);
    defer lexed.deinit(gpa);
    var ast = try parser.parse(gpa, src, &lexed.tokens);
    defer ast.deinit(gpa);
    try testing.expectEqual(0, ast.summary.error_count);
    try testing.expectEqual(6, ast.rootItems().len);
    try testing.expectEqual(2, ast.summary.fn_count);
}

pub fn fieldDefaults() !void {
    const src =
        \\struct Options {
        \\    size: Size = Size { x: 1, y: 2 },
        \\    weights: Weights = Weights { .. },
        \\    enabled: bool = true,
        \\}
    ;
    const gpa = testing.allocator;
    var lexed = try lexer.lex(gpa, src);
    defer lexed.deinit(gpa);
    var ast = try parser.parse(gpa, src, &lexed.tokens);
    defer ast.deinit(gpa);
    try testing.expectEqual(0, ast.summary.error_count);
    try testing.expectEqual(1, ast.rootItems().len);
}

pub fn literalRows() !void {
    const gpa = testing.allocator;
    const rows: [32][18]u8 = @splat("[0x12, 0xAB],\n    ".*);
    const src = "const X: T = [" ++ @as([32 * 18]u8, @bitCast(rows)) ++ "[1, 2][0], [3, 4,], [5; 2]];";
    var lexed = try lexer.lex(gpa, src);
    defer lexed.deinit(gpa);
    var ast = try parser.parse(gpa, src, &lexed.tokens);
    defer ast.deinit(gpa);
    try testing.expectEqual(0, ast.summary.error_count);
    const tags = ast.nodes.items(.tag);
    const first = std.mem.findScalar(parser.NodeTag, tags, .expr_array) orelse return error.MissingArray;
    for (0..32) |i| {
        const row = first + i * 3;
        try testing.expectEqual(parser.NodeTag.expr_array, tags[row]);
        const start = ast.nodes.items(.lhs)[row];
        const end = ast.nodes.items(.rhs)[row];
        try testing.expectEqualSlices(u32, &.{ @intCast(row - 2), @intCast(row - 1) }, ast.extra_data.items[start..end]);
        const tok = ast.nodes.items(.main_tok)[row];
        try testing.expectEqual(tok + 1, ast.nodes.items(.main_tok)[row - 2]);
        try testing.expectEqual(tok + 3, ast.nodes.items(.main_tok)[row - 1]);
    }
    try testing.expectEqual(1, std.mem.countScalar(parser.NodeTag, tags, .expr_index));
    try testing.expectEqual(1, std.mem.countScalar(parser.NodeTag, tags, .expr_array_repeat));
}

pub fn denseTable() !void {
    const gpa = testing.allocator;
    const rows: [2048][6]u8 = @splat("[1,2],".*);
    const terms: [64][2]u8 = @splat("x+".*);
    const src = "const DATA: T = [" ++ @as([2048 * 6]u8, @bitCast(rows)) ++
        "]; fn tail() { " ++ @as([128]u8, @bitCast(terms)) ++ "x }";
    var lexed = try lexer.lex(gpa, src);
    defer lexed.deinit(gpa);
    var ast = try parser.parse(gpa, src, &lexed.tokens);
    defer ast.deinit(gpa);
    try testing.expectEqual(0, ast.summary.error_count);
    try testing.expectEqual(2, ast.rootItems().len);
    try testing.expectEqual(64, std.mem.countScalar(parser.NodeTag, ast.nodes.items(.tag), .expr_binary));
    try testing.expect(ast.nodes.len > lexed.tokens.len / 2 + 16);
    try testing.expect(ast.nodes.capacity < lexed.tokens.len * 3 / 5);
}

pub fn balancedSpans() !void {
    const gpa = testing.allocator;
    const src = "outer!{ { a } { b } } fn next() {} tail![[x]";
    var lexed = try lexer.lex(gpa, src);
    defer lexed.deinit(gpa);
    var ast = try parser.parse(gpa, src, &lexed.tokens);
    defer ast.deinit(gpa);
    const items = ast.rootItems();
    try testing.expectEqual(3, items.len);
    try testing.expectEqual(1, ast.summary.fn_count);
    try testing.expectEqual(ast.nodes.items(.main_tok)[items[1]], ast.nodes.items(.rhs)[items[0]]);
    try testing.expectEqual(lexed.tokens.len - 1, ast.nodes.items(.rhs)[items[2]]);
}
