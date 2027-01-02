const std = @import("std");
const expect = std.testing.expect;
const equal = std.testing.expectEqual;
const t = @import("tree.zig");
const Edition = @import("../ids.zig").Edition;
const Symbols = @import("../symbols.zig").Symbols;
const en = @import("entry.zig");
const heap = std.heap;
const testing = std.testing;

const Fixture = struct {
    a: std.mem.Allocator,
    syms: *Symbols,

    fn init(a: std.mem.Allocator) !Fixture {
        const syms = try a.create(Symbols);
        try syms.init(a);
        return .{ .a = a, .syms = syms };
    }

    fn read(self: Fixture, edition: Edition, entry: en.Entry, src: []const u8, refusal: ?[]const u8) !Sample {
        errdefer std.debug.print("{s} in {s}\n", .{ src, @tagName(edition) });
        return self.parse(try @import("source.zig").lex(self.a, self.syms, src, edition), entry, refusal);
    }

    /// The tokens at `places` come from `other`, as those that a macro gets from its caller.
    fn mixed(
        self: Fixture,
        edition: Edition,
        other: Edition,
        places: []const usize,
        entry: en.Entry,
        src: []const u8,
        refusal: ?[]const u8,
    ) !Sample {
        errdefer std.debug.print("{s} in {t} with {t} at {any}\n", .{ src, edition, other, places });
        var tokens = try @import("source.zig").lex(self.a, self.syms, src, edition);
        const origins = try self.a.alloc(@import("tokens.zig").Tokens.Origin, tokens.tags.len);
        for (origins, 0..) |*o, i| o.* = .{
            .context = .root,
            .span = .{ .buffer = @fromBackingInt(0), .token = @intCast(i) },
            .edition = if (std.mem.findScalar(usize, places, i) == null) edition else other,
        };
        tokens.origin = .{ .loose = origins };
        return self.parse(tokens, entry, refusal);
    }

    fn parse(self: Fixture, tokens: @import("tokens.zig").Tokens, entry: en.Entry, refusal: ?[]const u8) !Sample {
        const result = try @import("parse.zig").parse(self.a, &tokens, entry, 0);
        const faults = result.tree.faults();
        if (faults.len != 0) {
            errdefer std.debug.print("{s}\n", .{faults[0].message});
            const message = refusal orelse return error.UnexpectedFault;
            if (message.len != 0) try expect(std.mem.find(u8, faults[0].message, message) != null);
        } else if (refusal != null) return error.ExpectedFault;
        return .{ .tree = result.tree, .node = result.node, .tokens = tokens, .syms = self.syms };
    }
};

const Sample = struct {
    tree: t.Tree,
    node: t.Index,
    tokens: @import("tokens.zig").Tokens,
    syms: *Symbols,

    fn spelling(s: *const Sample, tok: t.Token) []const u8 {
        return s.syms.get(s.tokens.text.at(@backingInt(tok)));
    }

    fn item(s: *const Sample) @FieldType(t.Node, "item_fn") {
        return s.tree.as(.item_fn, s.tree.list(s.tree.as(.root, .none).items)[0]);
    }

    fn binding(s: *const Sample, n: t.Index, mode: t.Mode, mutable: bool) !void {
        const param = s.tree.as(.param, n);
        try equal(mode, param.mode);
        try equal(mutable, s.tree.as(.pat_bind, param.pat).flags.is_mut);
    }

    fn marked(s: *const Sample, n: t.Index, mode: t.Mode, value: t.Tag) !void {
        const mark = s.tree.as(.expr_mode, n);
        try equal(mode, mark.mode);
        try equal(value, s.tree.tag(mark.value));
    }
};

test "rust.syntax split captures preserve a parenthesized trait's binder and modifiers" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const fixture = try Fixture.init(arena.allocator());
    for ([_]struct { []const u8, u32, bool }{
        .{ "(for<'a> Fn(&'a u8)) + Send +=0", 1, false },
        .{ "(?Sized) + Send +=0", 0, true },
    }) |case| {
        const s = try fixture.read(.rust2021, .ty, case[0], null);
        const bounds = s.tree.list(s.tree.as(.ty_dyn, s.node).bounds);
        try equal(2, bounds.len);
        const first = s.tree.as(.bound_trait, bounds[0]);
        try equal(case[1], first.binder.len);
        try equal(case[2], first.flags.maybe);
    }
}

test "rust.syntax a return type with ambiguous bounds needs parentheses" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const fixture = try Fixture.init(arena.allocator());
    for ([_][]const u8{
        "Fn() -> dyn A+=0",
        "Fn() -> impl A + B=0",
        "dyn Fn() -> &dyn A+=0",
        "Fn() -> fn() -> dyn A+=0",
    }) |src| _ = try fixture.read(.rust2021, .ty, src, "ambiguous");
    for ([_][]const u8{
        "Fn() -> dyn A=0",
        "Fn() -> (impl A + B)+=0",
        "dyn Fn() -> &(dyn A)+=0",
        "Fn() -> for<'a> A+=0",
    }) |src| _ = try fixture.read(.rust2021, .ty, src, null);
}

test "rust.syntax count ranges use the existing pattern type only in 2027" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const fixture = try Fixture.init(arena.allocator());
    for ([_][]const u8{ "0..64", "1..=255", "Slot<0..N>" }) |src| {
        _ = try fixture.read(.blaze2027, .whole_ty, src, null);
        for ([_]Edition{ .rust2024, .blaze }) |edition| {
            _ = try fixture.read(edition, .whole_ty, src, "");
        }
    }
    const s = try fixture.read(.blaze2027, .whole_ty, "1..=255", null);
    const refined = s.tree.as(.ty_pattern, s.node);
    try equal(t.Index.none, refined.ty);
    try equal(t.RangeKind.closed, s.tree.as(.pat_range, refined.pat).kind);
    _ = try fixture.read(.blaze2027, .whole_ty, "Slot<4>", null);
    const fun = try fixture.read(
        .blaze2027,
        .file,
        "fn f(xs: &[u8], i: 0..xs.len()) -> 0..xs.len() { let j: 0..xs.len() = i; j }",
        null,
    );
    try expect(fun.tree.measure(fun.item().ret) != null);
    try expect(fun.tree.measure(fun.tree.as(.param, fun.tree.list(fun.item().params)[1]).ty) != null);
}

test "rust.syntax modes parameters and result sources" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const fixture = try Fixture.init(arena.allocator());
    const s = try fixture.read(
        .blaze2027,
        .file,
        "fn f(a: A, #[attr] mut b: B, move c: C, move mut d: D, mut (x,y): Pair) -> &T from a, b.c where T: X using mut log: L / {io} {}",
        null,
    );
    const f = s.item();
    const params = s.tree.list(f.params);
    try equal(6, params.len);
    try s.binding(params[0], .look, false);
    try s.binding(params[1], .change, false);
    try equal(1, s.tree.as(.param, params[1]).attrs.len);
    try s.binding(params[2], .keep, false);
    try s.binding(params[3], .keep, true);
    const pair = s.tree.as(.param, params[4]);
    try equal(.change, pair.mode);
    try equal(.pat_tuple, s.tree.tag(pair.pat));
    try s.binding(params[5], .rust, true);
    const sources = s.tree.list(f.from);
    try equal(2, sources.len);
    const left = s.tree.as(.from_source, sources[0]);
    const right = s.tree.as(.from_source, sources[1]);
    try testing.expectEqualStrings("a", s.spelling(left.name));
    try equal(.none, left.field);
    try testing.expectEqualStrings("b", s.spelling(right.name));
    try testing.expectEqualStrings("c", s.spelling(right.field.unwrap().?));
    try expect(f.effects.start != f.effects.end);
    for ([_]struct { []const u8, t.Mode, bool }{
        .{ "extern fn f(mut a: A);", .rust, true },
        .{ "extern \"C\" fn f(mut a: A);", .rust, true },
        .{ "extern \"Rust\" fn f(mut a: A);", .change, false },
    }) |case| {
        const file = try fixture.read(.blaze2027, .file, case[0], null);
        try file.binding(file.tree.list(file.item().params)[0], case[1], case[2]);
    }
    const foreign = try fixture.read(.blaze2027, .foreign_items, "fn f(mut a: A, ...);", null);
    const args = foreign.tree.list(foreign.item().params);
    try foreign.binding(args[0], .rust, true);
    try equal(.rust, foreign.tree.as(.param, args[1]).mode);
    const bare = try fixture.read(.blaze2027, .whole_ty, "fn(a: A)", null);
    try bare.binding(bare.tree.list(bare.tree.as(.ty_fn, bare.node).params)[0], .rust, false);
    _ = try fixture.read(.blaze2027, .whole_ty, "dyn Fn(&Row) -> bool", null);
}

test "rust.syntax code marks only a named callback and consumes it once" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const fixture = try Fixture.init(arena.allocator());
    for ([_]Edition{ .rust2024, .blaze, .blaze2027 }) |edition| {
        const s = try fixture.read(edition, .file, "fn code(code: u8, code check: fn() -> bool) {}", null);
        try expect(s.item().flags.code_params);
        const params = s.tree.list(s.item().params);
        try equal(.no, s.tree.as(.param, params[0]).code);
        const check = s.tree.as(.param, params[1]);
        try equal(.yes, check.code);
        try equal(.keep, check.mode);
        const ty = s.tree.as(.ty_impl, check.ty);
        const bound = s.tree.as(.bound_trait, s.tree.list(ty.bounds)[0]);
        try expect(bound.flags.callback and bound.flags.once);
        _ = try fixture.read(edition, .file, "fn run<F: FnOnce()>(code check: F) {}", null);
        _ = try fixture.read(edition, .file, "fn run(code check: fn(u8)) {}", "code parameter");
    }
}

test "rust.syntax modes receivers" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const fixture = try Fixture.init(arena.allocator());
    for ([_]struct { []const u8, bool, t.Mutability, t.Tag }{
        .{ "self", true, .not, .ty_self_implicit },
        .{ "mut self", true, .mut, .ty_self_implicit },
        .{ "move self", false, .not, .ty_self_implicit },
        .{ "move mut self", false, .mut, .ty_self_implicit },
        .{ "self: Pin<&mut Self>", false, .not, .ty_path },
    }) |case| {
        const src = try std.fmt.allocPrint(fixture.a, "fn f({s}, x: X) -> &T from self.field;", .{case[0]});
        for ([_]en.Entry{ .trait_items, .impl_items }) |entry| {
            const s = try fixture.read(.blaze2027, entry, src, null);
            const params = s.tree.list(s.item().params);
            const recv = s.tree.as(.param_self, params[0]);
            try equal(case[1], recv.by_ref == .yes);
            try equal(case[2], recv.mutability);
            try equal(case[3], s.tree.tag(recv.ty));
            try equal(.kw_self, s.tokens.tags[@backingInt(recv.name)]);
            try s.binding(params[1], .look, false);
        }
    }
}

test "rust.syntax modes call arguments and pattern inputs" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const fixture = try Fixture.init(arena.allocator());
    for ([_][]const u8{
        "f(mut a+b, .size > 10k, move x.y)",
        "rows.where(mut a+b, .size > 10k, move x.y)",
    }, 0..) |src, i| {
        const s = try fixture.read(.blaze2027, .whole_expr, src, null);
        const args = s.tree.list(if (i == 0)
            s.tree.as(.expr_call, s.node).args
        else
            s.tree.as(.expr_method, s.node).args);
        try s.marked(args[0], .change, .expr_binary);
        try expect(s.tree.as(.expr_closure, args[1]).flags.row);
        try s.marked(args[2], .keep, .expr_field);
    }
    const c = try fixture.read(.blaze2027, .whole_expr, "f(move |mut x| x, move || x, static move || x)", null);
    const closures = c.tree.list(c.tree.as(.expr_call, c.node).args);
    for (closures) |n| try expect(c.tree.as(.expr_closure, n).flags.is_move);
    try c.binding(c.tree.list(c.tree.as(.expr_closure, closures[0]).params)[0], .rust, true);
    try expect(c.tree.as(.expr_closure, closures[2]).flags.is_static);
    const b = try fixture.read(.blaze2027, .stmts,
        \\let (a,b) = move v;
        \\match mut v {}
        \\for x in move v {}
        \\if let Some(x) = mut v && let Some(y) = move w {}
        \\while let Some(x) = move v {}
    , null);
    const tree = &b.tree;
    const stmts = tree.list(tree.as(.block, b.node).stmts);
    try b.marked(tree.as(.stmt_let, stmts[0]).init, .keep, .expr_path);
    try b.marked(tree.as(.expr_match, tree.as(.stmt_expr, stmts[1]).value).value, .change, .expr_path);
    try b.marked(tree.as(.expr_for, tree.as(.stmt_expr, stmts[2]).value).iter, .keep, .expr_path);
    const cond = tree.as(.expr_binary, tree.as(.expr_if, tree.as(.stmt_expr, stmts[3]).value).cond);
    try b.marked(tree.as(.expr_let, cond.lhs).value, .change, .expr_path);
    try b.marked(tree.as(.expr_let, cond.rhs).value, .keep, .expr_path);
    const loop = tree.as(.expr_while, tree.as(.stmt_expr, stmts[4]).value);
    try b.marked(tree.as(.expr_let, loop.cond).value, .keep, .expr_path);
}

test "rust.syntax modes operators bind at comparison and between disjunction and range" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const fixture = try Fixture.init(arena.allocator());
    const s = try fixture.read(.blaze2027, .whole_expr, "out = a || b ?? c ?? d..e ?? f", null);
    const tr = &s.tree;
    const range = tr.as(.expr_range, tr.as(.expr_assign, s.node).rhs);
    const first = tr.as(.expr_default, range.start);
    try equal(.or_, tr.as(.expr_binary, first.value).op);
    try equal(.expr_default, tr.tag(first.other));
    try equal(.expr_default, tr.tag(range.end));
    const cond = try fixture.read(.blaze2027, .whole_expr, "x + y is Some(n) && n > 0", null);
    const both = cond.tree.as(.expr_binary, cond.node);
    try equal(.and_, both.op);
    const test_pat = cond.tree.as(.expr_is, both.lhs);
    try equal(.add, cond.tree.as(.expr_binary, test_pat.value).op);
    try equal(.pat_tuple_struct, cond.tree.tag(test_pat.pat));
    const head = try fixture.read(.blaze2027, .whole_expr, "if x is None {}", null);
    try equal(.expr_is, head.tree.tag(head.tree.as(.expr_if, head.node).cond));
    const record = try fixture.read(.blaze2027, .whole_expr, "if x is S { a } && a {}", null);
    const chain = record.tree.as(.expr_binary, record.tree.as(.expr_if, record.node).cond);
    try equal(.pat_struct, record.tree.tag(record.tree.as(.expr_is, chain.lhs).pat));
    const or_pat = try fixture.read(.blaze2027, .whole_expr, "x is (A | B)", null);
    try equal(.pat_or, or_pat.tree.tag(or_pat.tree.as(.pat_paren, or_pat.tree.as(.expr_is, or_pat.node).pat).pat));
    const text = try fixture.read(.blaze2027, .whole_expr, "f\"{x}\"", null);
    try equal(.expr_text, text.tree.tag(text.node));
    try equal(.str_lit, text.tokens.tags[@backingInt(text.tree.token(text.node))]);
}

test "rust.syntax modes diagnostics and edition boundaries" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const fixture = try Fixture.init(arena.allocator());
    for ([_]struct { en.Entry, []const u8, []const u8 }{
        .{ .file, "fn f(&self);", "write `self`" },
        .{ .file, "fn f(&mut self);", "write `mut self`" },
        .{ .file, "fn f(move self: T);", "write `self: T`" },
        .{ .file, "fn f(move args: ...);", "write `args: ...` without `move`" },
        .{ .file, "fn f() -> T from;", "write a parameter or its field after `from`" },
        .{ .whole_expr, "x??", "write `(x?)?`" },
        .{ .whole_expr, "f(x??, y)", "write `(x?)?`" },
        .{ .whole_expr, "x is A == y", "parentheses" },
        .{ .whole_expr, "x == y is A", "parentheses" },
        .{ .whole_expr, "x is A is B", "parentheses" },
        .{ .whole_expr, "x is A | B", "write alternatives in parentheses" },
    }) |case| _ = try fixture.read(.blaze2027, case[0], case[1], case[2]);
    for ([_]Edition{ .rust2024, .blaze, .blaze2027 }) |ed| {
        for ([_][]const u8{ "mut x", "move x", "[move x]", "f \"text\"", "fr\"raw\"", "fb\"bytes\"" }) |bad|
            _ = try fixture.read(ed, .whole_expr, bad, "");
        _ = try fixture.read(ed, .stmts, "let is = 1; is(x.is); from(x.from);", null);
        const names = try fixture.read(ed, .file, "fn from(from: T) -> from;", null);
        try equal(0, names.item().from.len);
        const tries = try fixture.read(ed, .whole_expr, "x? ?", null);
        try equal(.expr_try, tries.tree.tag(tries.tree.as(.expr_try, tries.node).value));
        if (ed == .blaze2027) continue;
        const rust = try fixture.read(ed, .file, "fn f(mut self, mut x: X);", null);
        const params = rust.tree.list(rust.item().params);
        try equal(.no, rust.tree.as(.param_self, params[0]).by_ref);
        try rust.binding(params[1], .rust, true);
        _ = try fixture.read(ed, .file, "fn f(&self); fn g(&mut self);", null);
        const joint = try fixture.read(ed, .whole_expr, "x??", null);
        try equal(.expr_try, joint.tree.tag(joint.tree.as(.expr_try, joint.node).value));
        for ([_][]const u8{
            "f(move x)", "f(mut x)",       "x is A",             "x ?? y",
            "f\"hi\"",   "match mut x {}", "for x in move v {}", "if let x = mut v {}",
        }) |bad|
            _ = try fixture.read(ed, .whole_expr, bad, "");
        for ([_][]const u8{ "fn f(move x: X);", "fn f(move self);", "fn f() -> T from a;" }) |bad|
            _ = try fixture.read(ed, .file, bad, "");
    }
}

test "rust.syntax modes follow each expansion token" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const fixture = try Fixture.init(arena.allocator());
    const src = "fn f(mut a: T, mut b: T) -> from from b;";
    const s = try fixture.mixed(.rust2024, .blaze2027, &.{ 8, 15 }, .file, src, null);
    const params = s.tree.list(s.item().params);
    try s.binding(params[0], .rust, true);
    try s.binding(params[1], .change, false);
    try equal(1, s.item().from.len);
}

test "rust.syntax test declarations are contextual module items in Blaze" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const fixture = try Fixture.init(arena.allocator());
    for ([_]Edition{ .blaze, .blaze2027 }) |ed| {
        const s = try fixture.read(ed, .file, "#[ignore] test adds_two { assert_eq!(2 + 2, 4); }", null);
        try equal(0, s.item().params.len);
        try equal(t.Index.none, s.item().ret);
        try equal(t.Tag.lazy_body, s.tree.tag(s.item().body));
        try testing.expectEqualStrings("adds_two", s.spelling(s.item().name));
        _ = try fixture.read(ed, .file, "fn test() {} test!{} test::sample!();", null);
        for ([_][]const u8{
            "test t() {}",
            "test t<T> {}",
            "test t -> bool {}",
            "test t;",
            "test \"title\" {}",
        }) |src| {
            _ = try fixture.read(ed, .file, src, "write a test");
        }
        for ([_][]const u8{ "impl A { test t {} }", "trait A { test t {} }", "extern { test t {} }" }) |src| {
            _ = try fixture.read(ed, .file, src, "module");
        }
        _ = try fixture.read(ed, .file, "pub test t {}", "");
        _ = try fixture.read(ed, .file, "unsafe test t {}", "");
    }
    for ([_]Edition{ .rust2015, .rust2018, .rust2021, .rust2024 }) |ed| {
        _ = try fixture.read(ed, .file, "test t {}", "");
        _ = try fixture.read(ed, .file, "fn test() {} test!{} #[test] fn t() {}", null);
    }
}

test "rust.syntax sealed qualifies only a Blaze 2027 struct or union" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const fixture = try Fixture.init(arena.allocator());
    const s = try fixture.read(.blaze2027, .file,
        \\pub(crate) sealed type A(sealed: u32)
        \\sealed union U { n: i32 }
        \\type B(sealed, sealed::T)
        \\fn sealed() { sealed type Local(i32) }
    , null);
    const items = s.tree.list(s.tree.as(.root, .none).items);
    try equal(t.Seal.yes, s.tree.as(.item_struct, items[0]).sealed);
    try equal(t.Seal.yes, s.tree.as(.item_union, items[1]).sealed);
    try equal(t.Seal.no, s.tree.as(.item_struct, items[2]).sealed);
    _ = try fixture.read(.blaze2027, .file, "sealed type E { V }", "");
    _ = try fixture.read(.blaze2027, .file, "type S(sealed x: u32)", "Split");
    _ = try fixture.read(.blaze2027, .file, "type S(sealed u32)", "Split");
    for ([_]Edition{ .rust2021, .blaze }) |ed| {
        _ = try fixture.read(ed, .file, "sealed struct S;", "");
        _ = try fixture.read(ed, .file, "struct sealed { sealed: u32 }", null);
    }
}

test "rust.syntax waiting is not a function qualifier in Blaze 2027" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const fixture = try Fixture.init(arena.allocator());
    const source = "async fn read() {}";
    _ = try fixture.read(.rust2024, .file, source, null);
    _ = try fixture.read(.blaze2027, .file, source, "remove async");
    for ([_][]const u8{ "async move {}", "async || x", "f().await", "for await x in xs {}" }) |expr| {
        _ = try fixture.read(.rust2024, .whole_expr, expr, null);
        _ = try fixture.read(.blaze2027, .whole_expr, expr, "wait");
    }
    _ = try fixture.read(.blaze2027, .file, "type Pin() fn read() { f(); m!(async); }", null);
}

test "rust.syntax names distinguish records from tuples and follow positional arguments" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const fixture = try Fixture.init(arena.allocator());
    const call = try fixture.read(.blaze2027, .whole_expr, "open(p, create:, options: (a:, b: 1))", null);
    const args = call.tree.list(call.tree.as(.expr_call, call.node).args);
    try equal(3, args.len);
    try equal(.expr_path, call.tree.tag(args[0]));
    try equal(.yes, call.tree.as(.expr_struct_field, args[1]).shorthand);
    const options = call.tree.as(.expr_struct_field, args[2]).value;
    try equal(2, call.tree.as(.expr_struct, options).fields.len);
    const ty = try fixture.read(.blaze2027, .whole_ty, "(a: T, b: U = 1)", null);
    try equal(.ty_record, ty.tree.tag(ty.node));
    for ([_][]const u8{ "(a:, b: x, ..)", "S(a:, b: x, ..)", "S { a, b: x, .. }" }) |src| {
        const pat = try fixture.read(.blaze2027, .whole_pat, src, null);
        try equal(.yes, pat.tree.as(.pat_struct, pat.node).rest);
    }
    _ = try fixture.read(.blaze2027, .whole_expr, "open(create:, p)", "positional arguments");
    _ = try fixture.read(.blaze2027, .whole_expr, "{ a: 1 }", "parentheses");
    _ = try fixture.read(.rust2024, .whole_expr, "(a: 1)", "");
}

test "rust.syntax a const block is no pattern and no end of a range" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const fixture = try Fixture.init(arena.allocator());
    // A fragment of a macro ends where the pattern does, so that a fault has to stop it.
    for ([_][]const u8{
        "const { 2 }",    "const { 2 }..=4", "0..=const { 2 }",   "0..const { 2 }",  "const X",
        "..=const { 2 }", "&const { 2 }",    "C(0..const { 2 })", "x @ const { 2 }",
    }) |src| _ = try fixture.read(.rust2024, .pat, src, "`const` begins no pattern");
    // An end of a range that is a type can be one in our language, and not in Rust.
    for ([_][]const u8{
        "u32 is 0..=const { 9 }",                "u32 is const { 1 }..=9",
        "u8 is (const { 1 }..=const { 9 })",     "i8 is (..const { 0 - 1 } | 5..)",
        "i8 is ((..const { 0 - 1 }) | (5..=7))",
    }) |src| {
        _ = try fixture.read(.blaze2027, .whole_ty, src, null);
        _ = try fixture.read(.rust2024, .whole_ty, src, "`const` begins no pattern");
    }
    // In a macro the first end can come from a caller in the other edition. The macro wrote `is`.
    const src = "u32 is 0..=const { 9 }";
    _ = try fixture.mixed(.blaze2027, .rust2024, &.{2}, .whole_ty, src, null);
    _ = try fixture.mixed(.rust2024, .blaze2027, &.{2}, .whole_ty, src, "`const` begins no pattern");
}

test "rust.syntax record upgrade distinguishes blocks, fields and constructors" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const fixture = try Fixture.init(a);
    const src = "fn f() { let S { a } = S { a: { x: 1, y } }; }";
    const tokens = try @import("source.zig").lex(a, fixture.syms, src, .blaze2027);
    for ([_]bool{ false, true }) |typed| {
        var changes: @import("parse.zig").RecordChanges = .{ .typed = typed };
        try changes.collect(a, &tokens);
        const expected: []const []const u8 = if (typed) &.{ "(", ":)", "(", "(", ":)", ")" } else &.{ "(", ":)" };
        try equal(expected.len, changes.edits.items.len);
        for (expected, changes.edits.items) |text, edit| try testing.expectEqualStrings(text, edit.text);
    }
}

test "rust.syntax type preserves product fields, choice forms and aliases" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const fixture = try Fixture.init(arena.allocator());
    const s = try fixture.read(.blaze2027, .file,
        \\/// Pair
        \\#[repr(C)]
        \\pub type Pair<T> where T: Bound, (
        \\    /// First
        \\    #[cfg(active)] pub(crate) a: T,
        \\    b: u32 = 1,
        \\)
        \\type Wrap<T>(pub T) where T: Bound,
        \\type Marker()
        \\#[repr(u8)]
        \\type Choice<T> where T: Bound {
        \\    /// First
        \\    A | B(T) | C(x: T) | D = 4 | E
        \\}
        \\type Never {}
        \\type Alias = Wrap<u8>;
    , null);
    const tree = &s.tree;
    const items = tree.list(tree.as(.root, .none).items);
    try equal(6, items.len);
    const pair = tree.as(.item_struct, items[0]);
    try equal(2, pair.attrs.len);
    try equal(t.VisKind.public, tree.as(.visibility, pair.vis).kind);
    try equal(1, tree.as(.generics, pair.generics).params.len);
    try equal(1, tree.as(.generics, pair.generics).where_.len);
    const fields = tree.list(tree.as(.data_record, pair.data).fields);
    try equal(2, fields.len);
    const field = tree.as(.field, fields[0]);
    try equal(2, field.attrs.len);
    try equal(t.VisKind.crate, tree.as(.visibility, field.vis).kind);
    try expect(tree.as(.field, fields[1]).default != .none);
    const wrap = tree.as(.item_struct, items[1]);
    try equal(1, tree.as(.generics, wrap.generics).where_.len);
    try equal(1, tree.as(.data_tuple, wrap.data).fields.len);
    try equal(0, tree.as(.data_tuple, tree.as(.item_struct, items[2]).data).fields.len);
    const choice = tree.as(.item_enum, items[3]);
    try equal(1, choice.attrs.len);
    try equal(1, tree.as(.generics, choice.generics).where_.len);
    const forms = tree.list(choice.variants);
    try equal(5, forms.len);
    try equal(1, tree.as(.variant, forms[0]).attrs.len);
    try equal(t.Tag.data_unit, tree.tag(tree.as(.variant, forms[0]).data));
    try equal(t.Tag.data_tuple, tree.tag(tree.as(.variant, forms[1]).data));
    try equal(t.Tag.data_record, tree.tag(tree.as(.variant, forms[2]).data));
    try expect(tree.as(.variant, forms[3]).discriminant != .none);
    try equal(0, tree.as(.item_enum, items[4]).variants.len);
    try equal(t.Tag.item_type, tree.tag(items[5]));
}

test "rust.syntax old declarations offer token edits that parse as types" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const fixture = try Fixture.init(a);
    const src = "pub struct S { x: T } struct P(T); struct U; enum E { A, B(T), C { x: T }, D = 1 | 2, F, }";
    _ = try fixture.read(.rust2024, .file, src, null);
    _ = try fixture.read(.blaze, .file, src, null);
    _ = try fixture.read(.blaze2027, .file, src, "type S");
    _ = try fixture.read(.blaze2027, .file, "enum E {}", "type E");
    const tokens = try @import("source.zig").lex(a, fixture.syms, src, .blaze2027);
    var changes: @import("parse.zig").RecordChanges = .{ .typed = false };
    try changes.collect(a, &tokens);
    var out: std.ArrayList(u8) = .empty;
    var pos: usize = 0;
    for (changes.edits.items) |edit| {
        const start = tokens.starts.?.at(edit.token);
        try expect(std.mem.startsWith(u8, src[start..], edit.original));
        try out.appendSlice(a, src[pos..start]);
        try out.appendSlice(a, edit.text);
        pos = start + edit.original.len;
    }
    try out.appendSlice(a, src[pos..]);
    const converted = try fixture.read(.blaze2027, .file, out.items, null);
    const items = converted.tree.list(converted.tree.as(.root, .none).items);
    try equal(4, items.len);
    try equal(5, converted.tree.as(.item_enum, items[3]).variants.len);
}

test "rust.syntax inferred named constants require an initializer and the Blaze 2027 edition" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const f = try Fixture.init(arena.allocator());
    const src = "const LABEL = true;";
    _ = try f.read(.blaze2027, .file, src, null);
    for ([_]Edition{ .rust2015, .rust2018, .rust2021, .rust2024, .blaze }) |edition|
        _ = try f.read(edition, .file, src, "expected colon");
    for ([_][]const u8{ "const LABEL;", "static LABEL = true;", "trait T { const LABEL = true; }" }) |text|
        _ = try f.read(.blaze2027, .file, text, "expected colon");
}

test "rust.syntax a function says what it yields" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const f = try Fixture.init(arena.allocator());
    for ([_]Edition{ .blaze, .blaze2027 }) |edition| {
        const plain = try f.read(
            edition,
            .file,
            "fn live(self_: &[i32]) yields &i32 where i32: Sized { yield &self_[0]; }",
            null,
        );
        try expect(plain.item().flags.yields and plain.item().flags.is_gen and plain.item().ret != .none);
        // A shared receiver is written `self` in Blaze 2027.
        _ = try f.read(edition, .file, if (edition == .blaze2027)
            "trait T { fn all(self) yields i32; } impl T for i32 { fn all(self) yields i32 { yield *self; } }"
        else
            "trait T { fn all(&self) yields i32; } impl T for i32 { fn all(&self) yields i32 { yield *self; } }", null);
        // It is a word only after the parameters of a function, so a program can go on using the name.
        const named = try f.read(edition, .file, "fn yields(yields: yields) -> yields { yields }", null);
        try expect(!named.item().flags.yields);
        // Each refusal says what to write.
        _ = try f.read(edition, .file, "async fn f() yields i32 {}", "remove async before fn");
        _ = try f.read(edition, .file, "const fn f() yields i32 {}", "remove const before fn");
        _ = try f.read(edition, .file, "fn f() yields i32 -> i32 {}", "remove the result");
    }
    _ = try f.read(
        .rust2024,
        .file,
        "fn f() yields i32 {}",
        "write `gen fn f() -> T`, or move the package to Blaze 2027",
    );
    _ = try f.read(.rust2024, .file, "gen fn f() -> i32 {}", null);
}
