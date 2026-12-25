const std = @import("std");
const t = std.testing;
const h = @import("../hir.zig");
const ids = @import("../../ids.zig");
const Symbols = @import("../../symbols.zig").Symbols;
const A = std.mem.Allocator;
const heap = std.heap;

fn fixture(a: A, edition: ids.Edition, comptime source: []const u8) !h.Body {
    return withLibrary(a, edition, source, null);
}

fn withLibrary(a: A, edition: ids.Edition, comptime source: []const u8, comptime library: ?[]const u8) !h.Body {
    const File = struct {
        fn read(_: A, _: []const u8) anyerror![]const u8 {
            return source;
        }
    };
    const symbols = try a.create(Symbols);
    try symbols.init(a);
    const front = @import("../../names/crate.zig");
    const lib: ?front.Crate = if (library) |src|
        try front.build(a, .{
            .symbols = symbols,
            .id = @fromBackingInt(0),
            .name = "std",
            .file = "std.rs",
            .source = src,
            .read = File.read,
            .edition = .rust2024,
        })
    else
        null;
    if (lib) |*l| try t.expectEqual(0, l.faults().len);
    const names = try front.build(a, .{
        .symbols = symbols,
        .libraries = if (lib) |*l| &.{l} else &.{},
        .id = @fromBackingInt(@as(u32, @intFromBool(lib != null))),
        .name = "sample",
        .file = "lib.rs",
        .source = try @import("../../syntax/spelled.zig").spelled(a, edition, source),
        .read = File.read,
        .edition = edition,
    });
    for (names.faults()) |fault| std.debug.print("{s} {s}\n", .{ @tagName(fault.code), fault.text });
    try t.expectEqual(0, names.faults().len);
    for (names.children(names.table.root)) |d| {
        const row = names.row(d);
        if (row.kind == .impl) {
            for (names.children(d)) |child| {
                if (names.row(child).kind == .assoc_fn and
                    std.mem.eql(u8, names.text(names.row(child).name), "example"))
                    return @import("mod.zig").lower(a, &names, child, symbols);
            }
        }
        if (row.kind == .fn_ and std.mem.eql(u8, names.text(row.name), "example"))
            return @import("mod.zig").lower(a, &names, d, symbols);
    }
    return error.MissingTestDefinition;
}

fn node(b: *const h.Body, e: h.Expr) h.Node {
    return b.exprs[@backingInt(e)];
}

fn tail(b: *const h.Body) h.Node {
    return node(b, node(b, b.value).block.tail.unwrap().?);
}

fn use(b: *const h.Body, e: h.Expr, through: bool) !h.Local {
    const n = node(b, e);
    if (through) try t.expect(n == .unary and n.unary.op == .deref);
    const value = if (through) node(b, n.unary.value) else n;
    try t.expect(value == .local);
    try t.expectEqual(through, b.locals[@backingInt(value.local)].through);
    return value.local;
}

test "rust.body only a code argument becomes a zero parameter closure" {
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const b = try fixture(arena.allocator(), .blaze2027,
        \\fn run(tag: u8, code test: fn() -> bool) -> bool { test() }
        \\fn example(n: u8) { run(n, n > 1) }
    );
    const args = b.list(tail(&b).call.args);
    const n = try use(&b, args[0], false);
    const code = node(&b, args[1]).closure;
    try t.expectEqual(0, code.params.len);
    try t.expect(!code.by_move);
    try t.expectEqual(n, try use(&b, node(&b, code.body).binary.lhs, false));
}

test "rust.body modes through names in assignment, borrow, macro, format and closure" {
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const source =
        \\struct S(u8);
        \\type Alias = u8;
        \\fn example(mut x:S, y:S, z:u8, a:Alias) {
        \\    x = y;
        \\    (&x, read!(x), render!("{x}"), || x, x.0, z, a)
        \\}
    ;
    for ([_]ids.Edition{ .rust2024, .blaze, .blaze2027 }) |ed| {
        const b = try withLibrary(arena.allocator(), ed, source,
            \\pub mod pre { pub mod rust_2024 {} }
            \\#[prelude_import] use crate::pre::rust_2024::*;
            \\#[macro_export] macro_rules! read { ($x:ident) => { $x } }
            \\#[macro_export] #[rustc_builtin_macro(format_args)] macro_rules! render {()=>{}}
        );
        const active = ed == .blaze2027;
        const assign = node(&b, b.list(node(&b, b.value).block.stmts)[0].expr.value).assign;
        const x = try use(&b, assign.lhs, active);
        try t.expect(x != try use(&b, assign.rhs, active));
        const tuple = b.list(tail(&b).tuple);
        try t.expectEqual(x, try use(&b, node(&b, tuple[0]).borrow.value, active));
        try t.expectEqual(x, try use(&b, tuple[1], active));
        try t.expectEqual(x, try use(&b, node(&b, tuple[2]).format.args[0], active));
        try t.expectEqual(x, try use(&b, node(&b, tuple[3]).closure.body, active));
        try t.expectEqual(x, try use(&b, node(&b, tuple[4]).field.value, active));
        _ = try use(&b, tuple[5], false);
        _ = try use(&b, tuple[6], active);
    }
}

test "rust.body modes call arguments, constructors, loop heads and pattern editions" {
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const source =
        \\struct S(u8);
        \\enum E { V(u8) }
        \\fn f(x:u8)->u8{x}
        \\fn example(xs:[u8;2], x:u8) {
        \\    f(f(x)); x.method(x); S(x); E::V(x);
        \\    for item in xs { item; }
        \\    for elt in [x] { elt; }
        \\    let y = xs;
        \\    let [a,b] = (xs);
        \\    if let [c,_] = xs { c; }
        \\    while let [_,d] = xs { d; break; }
        \\    match xs[0] { n @ 0..=3 | n @ 5 => n, _ => 0 }
        \\}
    ;
    for ([_]ids.Edition{ .rust2024, .blaze, .blaze2027 }) |ed| {
        const b = try fixture(arena.allocator(), ed, source);
        const active = ed == .blaze2027;
        const look: h.Look = if (active) .looks else .moves;
        const stmts = b.list(node(&b, b.value).block.stmts);
        try t.expectEqual(if (active) @as(usize, 4) else 0, b.passes.len);
        if (active) {
            for (b.passes, 0..) |p, i| {
                if (i != 0) try t.expect(@backingInt(b.passes[i - 1].expr) < @backingInt(p.expr));
                try t.expectEqual(p.kind, b.passed(p.expr).?);
            }
            const outer = node(&b, stmts[0].expr.value).call;
            const nested = b.list(outer.args)[0];
            try t.expect(b.passed(nested) == .argument);
            try t.expect(b.passed(b.list(node(&b, nested).call.args)[0]) == .argument);
            const method = node(&b, stmts[1].expr.value).method;
            try t.expect(b.passed(b.list(method.args)[0]) == .argument);
            try t.expect(b.passed(method.receiver) == null);
            try t.expect(b.passes[3].kind == .iterated);
            _ = try use(&b, b.passes[3].expr, true);
        } else for (b.locals) |local| try t.expect(!local.through);
        for (stmts[4..6]) |s| {
            const loop = node(&b, s.expr.value).match;
            const inner = node(&b, node(&b, b.list(loop.arms)[0].body).loop.body).match;
            try t.expect(loop.look == .moves and inner.look == .moves);
            const item = node(&b, b.list(inner.arms)[0].body).block;
            _ = try use(&b, b.list(item.stmts)[0].expr.value, false);
        }
        try t.expect(stmts[6].let.look == .moves);
        try t.expectEqual(look, stmts[7].let.look);
        var conditions: usize = 0;
        for (b.exprs) |n| {
            if (n == .let_) {
                conditions += 1;
                try t.expectEqual(look, n.let_.look);
            }
        }
        try t.expectEqual(2, conditions);
        const m = tail(&b).match;
        try t.expectEqual(look, m.look);
        try t.expect(!b.isPatternTest(node(&b, b.value).block.tail.unwrap().?));
        const arm = b.list(m.arms)[0];
        const binding = try use(&b, arm.body, active);
        const alts = b.list(b.pats[@backingInt(arm.pat)].or_);
        try t.expectEqual(2, alts.len);
        for (alts) |p| try t.expectEqual(binding, b.pats[@backingInt(p)].bind.local);
    }
}

test "rust.body modes explicitly change or keep arguments and places" {
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const b = try fixture(arena.allocator(), .blaze2027,
        \\fn f(mut a:u8,move b:u8){}
        \\fn example(move xs:[u8;2],mut x:u8) {
        \\    f(mut x,move x);
        \\    x.method(move xs,mut x);
        \\    for item in mut xs {}
        \\    for other in move xs {}
        \\    let [a,_] = mut xs;
        \\    match move xs { [b,_] => b }
        \\}
    );
    const stmts = b.list(node(&b, b.value).block.stmts);
    try t.expectEqual(3, b.passes.len);
    for (b.passes) |p| try t.expect(p.kind == .changed);
    const args = b.list(node(&b, stmts[0].expr.value).call.args);
    try t.expect(b.passed(args[0]) == .changed and b.passed(args[1]) == null);
    _ = try use(&b, args[0], true);
    const method = b.list(node(&b, stmts[1].expr.value).method.args);
    try t.expect(b.passed(method[0]) == null and b.passed(method[1]) == .changed);
    const xs = try use(&b, method[0], false);
    try t.expectEqual(xs, try use(&b, b.passes[2].expr, false));
    const let = stmts[4].let;
    try t.expect(let.look == .changes);
    const first = b.list(b.pats[@backingInt(let.pat)].slice)[0];
    try t.expect(b.locals[@backingInt(b.pats[@backingInt(first)].bind.local)].through);
    const m = tail(&b).match;
    try t.expect(m.look == .moves);
    _ = try use(&b, b.list(m.arms)[0].body, false);
}

test "rust.body modes parameter parts and redundant ref" {
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const b = try fixture(a, .blaze2027,
        \\fn example((x,y):(u8,u8),mut (a,b):(u8,u8)) { a = x; b = y; }
    );
    const params = b.list(node(&b, b.value).block.stmts);
    try t.expectEqual(2, params.len);
    try t.expect(params[0].let.look == .looks and params[1].let.look == .changes);
    var assignments: usize = 0;
    for (b.exprs) |n| {
        if (n == .assign) {
            assignments += 1;
            _ = try use(&b, n.assign.lhs, true);
            _ = try use(&b, n.assign.rhs, true);
        }
    }
    try t.expectEqual(2, assignments);
    inline for (.{ "ref", "ref mut" }) |mode| {
        const source = "fn example(x:u8){ match x { " ++ mode ++ " n => n } }";
        try t.expectError(
            error.@"remove `ref` or `ref mut` because the pattern already borrows this binding",
            fixture(a, .blaze2027, source),
        );
        _ = try fixture(a, .rust2024, source);
    }
}

test "rust.body modes is binds in a condition and yields bool elsewhere" {
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const b = try fixture(arena.allocator(), .blaze2027,
        \\type E { V(u8) | N }
        \\fn example(x:E) {
        \\    if x is E::V(n) && n > 3 { n; }
        \\    x is E::N
        \\}
    );
    const branch = node(&b, b.list(node(&b, b.value).block.stmts)[0].expr.value).if_;
    const cond = node(&b, branch.cond).binary;
    try t.expect(node(&b, cond.lhs).let_.look == .looks);
    const n = try use(&b, node(&b, cond.rhs).binary.lhs, true);
    try t.expectEqual(n, try use(&b, b.list(node(&b, branch.then).block.stmts)[0].expr.value, true));
    const m = tail(&b).match;
    try t.expect(m.look == .looks);
    try t.expect(b.isPatternTest(node(&b, b.value).block.tail.unwrap().?));
    const arms = b.list(m.arms);
    try t.expectEqual(2, arms.len);
    try t.expect(node(&b, arms[0].body).lit.bool);
    try t.expect(!node(&b, arms[1].body).lit.bool);
    try t.expect(b.pats[@backingInt(arms[1].pat)] == .wild);
}

test "rust.body modes default evaluates the alternative only on Break" {
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const b = try fixture(arena.allocator(), .blaze2027,
        \\type Option { Some(u8) | None }
        \\type Result { Ok(u8) | Err }
        \\fn example(move x:Option, move y:Result, z:u8) { x ?? y ?? z }
    );
    var m = tail(&b).match;
    for (b.params[0..2]) |input| {
        try t.expect(m.look == .moves and m.source == .question);
        const call = node(&b, m.value).call;
        try t.expect(node(&b, call.callee).path.base.lang == .branch);
        try t.expectEqual(b.pats[@backingInt(input)].bind.local, node(&b, b.list(call.args)[0]).local);
        const arms = b.list(m.arms);
        try t.expectEqual(2, arms.len);
        const yes = b.pats[@backingInt(arms[0].pat)].tuple_struct;
        try t.expect(yes.path.base.lang == .Continue);
        try t.expectEqual(b.pats[@backingInt(b.list(yes.elems)[0])].bind.local, node(&b, arms[0].body).local);
        const no = b.pats[@backingInt(arms[1].pat)].tuple_struct;
        try t.expect(no.path.base.lang == .Break);
        try t.expect(b.pats[@backingInt(b.list(no.elems)[0])] == .wild);
        const other = node(&b, arms[1].body);
        if (input == b.params[0]) {
            m = other.match;
        } else {
            try t.expectEqual(b.pats[@backingInt(b.params[2])].bind.local, other.local);
        }
    }
    try t.expectEqual(0, b.passes.len);
}

test "rust.body modes named places look while constants and temporaries move" {
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const source =
        \\static PLACE:u8 = 0;
        \\const ZERO:u8 = 0;
        \\fn example(x:(u8,), y:&u8) {
        \\    (match PLACE { ZERO => 1, k => k },
        \\     match (x.0) { k => k },
        \\     match *y { k => k },
        \\     match ZERO { k => k },
        \\     match 1 + 2 { k => k })
        \\}
    ;
    for ([_]ids.Edition{ .rust2024, .blaze, .blaze2027 }) |ed| {
        const b = try fixture(arena.allocator(), ed, source);
        const cases = b.list(tail(&b).tuple);
        try t.expectEqual(5, cases.len);
        for (cases, 0..) |e, i| {
            const m = node(&b, e).match;
            const through = ed == .blaze2027 and i < 3;
            try t.expectEqual(if (through) h.Look.looks else h.Look.moves, m.look);
            const arms = b.list(m.arms);
            if (i == 0) try t.expect(b.pats[@backingInt(arms[0].pat)] == .path);
            _ = try use(&b, arms[arms.len - 1].body, through);
        }
    }
}

test "rust.body modes interpolated text must have expanded" {
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const symbols = try a.create(Symbols);
    try symbols.init(a);
    const tokens = try @import("../../syntax/source.zig").lex(a, symbols, "fn f() { f\"{1}\" }", .blaze2027);
    const parsed = try @import("../../syntax/parse.zig").parseFull(a, &tokens);
    const tr = &parsed.tree;
    try t.expectEqual(0, tr.faults().len);
    const names = @import("sugar.zig").Fixture{
        .src = .{ .tokens = tokens, .tree = tr.*, .from = .{ .file = "lower.rs" } },
        .root = tr.list(tr.as(.root, .none).items)[0],
    };
    try t.expectError(error.ExpansionRoot, @import("mod.zig").lower(a, &names, ids.Def.fromRaw(0), symbols));
}

test "rust.body modes receivers look through self and exclude foreign and closure parameters" {
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    for ([_]ids.Edition{ .rust2024, .blaze, .blaze2027 }) |ed| {
        const b = try fixture(a, ed, "struct X; impl X { fn example(mut self) { (self, |v:X| v) } }");
        const pair = b.list(tail(&b).tuple);
        _ = try use(&b, pair[0], ed == .blaze2027);
        _ = try use(&b, node(&b, pair[1]).closure.body, false);
        const c = try fixture(a, ed, "struct X; extern \"C\" fn example(x:X) { x }");
        _ = try use(&c, node(&c, c.value).block.tail.unwrap().?, false);
    }
}

test "rust.body modes pass order includes a block reserved before its nested argument" {
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const src =
        \\struct S;
        \\fn take(x:S) -> S { x }
        \\fn example((x,y):(S,S)) {
        \\    let z = x;
        \\    let _ = y;
        \\    take({ take(z) })
        \\}
    ;
    for ([_]ids.Edition{ .rust2024, .blaze, .blaze2027 }) |ed| {
        const b = try fixture(arena.allocator(), ed, src);
        const active = ed == .blaze2027;
        const root = node(&b, b.value).block;
        const body = if (active) node(&b, root.tail.unwrap().?).block else root;
        const stmts = b.list(body.stmts);
        try t.expectEqual(2, stmts.len);
        for (stmts) |s| try t.expect(s.let.look == .moves);
        const block = b.list(node(&b, body.tail.unwrap().?).call.args)[0];
        const nested = node(&b, node(&b, block).block.tail.unwrap().?).call;
        const z = b.list(nested.args)[0];
        _ = try use(&b, z, false);
        if (active) {
            try t.expectEqual(2, b.passes.len);
            try t.expectEqual(block, b.passes[0].expr);
            try t.expectEqual(z, b.passes[1].expr);
            _ = try use(&b, b.list(root.stmts)[0].let.init.unwrap().?, true);
        } else {
            try t.expectEqual(0, b.passes.len);
            for (b.locals) |local| try t.expect(!local.through);
        }
    }
}
