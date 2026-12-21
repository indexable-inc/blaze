const std = @import("std");
const workspace = @import("../workspace/mod.zig");
const resolve = @import("../resolve/mod.zig");
const typeck = @import("../typeck.zig");
const run = @import("run.zig");

const Pair = struct {
    bad: []const u8,
    code: []const u8,
    token: []const u8,
    good: []const u8,
    bodies: u32 = 1,
};

// Oracle: rustc --edition 2024 --crate-type lib --emit=metadata
const cases = [_]Pair{
    .{ .bad = "pub struct N; pub fn f() -> impl Copy { N }", .good = "pub fn f() -> impl Copy { 1u32 }", .code = "E0277", .token = "N", .bodies = 1 },
    .{ .bad = "pub trait A { fn n(&self) -> u32; } pub fn f(x: &dyn A) -> bool { x.n() }", .good = "pub trait A { fn n(&self) -> u32; } pub fn f(x: &dyn A) -> u32 { x.n() }", .code = "E0308", .token = "n", .bodies = 1 },
    .{ .bad = "pub trait A { fn n(&self) -> u32; } pub fn f<T:A>(x: T) -> bool { x.n() }", .good = "pub trait A { fn n(&self) -> u32; } pub fn f<T:A>(x: T) -> u32 { x.n() }", .code = "E0308", .token = "n", .bodies = 1 },
    .{ .bad = "pub trait A { type Out; } pub struct S; impl A for S { type Out = u32; } pub fn f() -> <S as A>::Out { false }", .good = "pub trait A { type Out; } pub struct S; impl A for S { type Out = u32; } pub fn f() -> <S as A>::Out { 1u32 }", .code = "E0308", .token = "false", .bodies = 1 },
    .{ .bad = "pub fn f(x: (bool, u32)) -> bool { let (_,y) = x; y }", .good = "pub fn f(x: (bool, u32)) -> u32 { let (_,y) = x; y }", .code = "E0308", .token = "y", .bodies = 1 },
    .{ .bad = "pub struct S; impl S { fn val(&self) -> u32 { 1 } } pub fn f(x:S) -> bool { x.val() }", .good = "pub struct S; impl S { fn val(&self) -> u32 { 1 } } pub fn f(x:S) -> u32 { x.val() }", .code = "E0308", .token = "val", .bodies = 2 },
    .{ .bad = "pub trait A {} pub trait B:A {} fn g<T:A>(x:T){} pub fn f<T:B>(x:T) { g(x, 1) }", .good = "pub trait A {} pub trait B:A {} fn g<T:A>(x:T){} pub fn f<T:B>(x:T) { g(x) }", .code = "E0061", .token = "g", .bodies = 2 },
    .{ .bad = "pub fn f(x: &mut u32) -> &bool { x }", .good = "pub fn f(x: &mut u32) -> &u32 { x }", .code = "E0308", .token = "x", .bodies = 1 },
    .{
        .bad = "pub fn f() -> u32 { (|x: u32| x)(false) }",
        .code = "E0308",
        .token = "false",
        .good = "pub fn f() -> u32 { (|x: u32| x)(5) }",
    },
    .{
        .bad = "pub fn f() -> fn(u32) -> u32 { |x: u32| false }",
        .code = "E0308",
        .token = "false",
        .good = "pub fn f() -> fn(u32) -> u32 { |x: u32| x }",
    },
    .{
        .bad = "pub fn f() -> u32 { (|| -> u32 { false })() }",
        .code = "E0308",
        .token = "false",
        .good = "pub fn f(x: u32) -> u32 { (|| -> u32 { x })() }",
    },
    .{
        .bad = "pub fn a() -> u32 { \"x\" }",
        .code = "E0308",
        .token = "\"x\"",
        .good = "pub fn a() -> u32 { 1 }",
    },
    .{
        .bad = "pub fn b() -> u32 { nope_fn(1) }",
        .code = "E0425",
        .token = "nope_fn",
        .good = "fn add(x: u32) -> u32 { x } pub fn b() -> u32 { add(1) }",
        .bodies = 2,
    },
    .{
        .bad = "pub fn c(x: u32) -> u32 { x.nope_method() }",
        .code = "E0599",
        .token = "nope_method",
        .good = "pub fn c(x: u32) -> u32 { x.count_ones() }",
    },
    .{
        .bad = "pub fn d(x: NopeType) {}",
        .code = "E0412",
        .token = "NopeType",
        .good = "pub struct Known; pub fn d(x: Known) {}",
    },
    .{
        .bad = "use core::nope::Thing as Z;",
        .code = "E0432",
        .token = "nope",
        .good = "use core::marker::Copy as Z;",
        .bodies = 0,
    },
    .{
        .bad = "pub struct S { pub a: u32 }\npub fn g(s: S) -> u32 { s.b }",
        .code = "E0609",
        .token = "b",
        .good = "pub struct S { pub a: u32 } pub fn g(s: &S) -> u32 { s.a }",
    },
    .{
        .bad = "pub fn h1(_a: u32) {} pub fn h() { h1(1, 2) }",
        .code = "E0061",
        .token = "h1",
        .good = "pub fn h1(_a: u32) {} pub fn h() { h1(1) }",
        .bodies = 2,
    },
    .{
        .bad = "pub fn j1<T: Copy>(_a: T) {} pub struct N; pub fn j() { j1(N) }",
        .code = "E0277",
        .token = "N",
        .good = "pub fn j1<T: Copy>(_a: T) {} pub fn j() { j1(1u32) }",
        .bodies = 2,
    },
    .{
        .bad = "pub fn f(x: bool) -> u8 { if x { 1 } else { false } }",
        .code = "E0308",
        .token = "false",
        .good = "pub fn f(x: bool) -> u8 { if x { 1 } else { 2 } }",
    },
    .{
        .bad = "pub fn f() -> f32 { 1u8 }",
        .code = "E0308",
        .token = "1u8",
        .good = "pub fn f() -> f32 { let x = 1.0; x }",
    },
    .{
        .bad = "pub fn id<T>(x: T) -> T { true }",
        .code = "E0308",
        .token = "true",
        .good = "pub fn id<T>(x: T) -> T { x }",
    },
    .{
        .bad = "pub fn f() { let x: bool = 1; }",
        .code = "E0308",
        .token = "1",
        .good = "pub fn f() -> u16 { let x = 1; x }",
    },
    .{
        .bad = "pub fn f() -> u8 { return false; }",
        .code = "E0308",
        .token = "false",
        .good = "pub fn f() -> u8 { return 2; }",
    },
    .{
        .bad = "pub fn f(x: bool) -> u8 { match x { true => 1, _ => false } }",
        .code = "E0308",
        .token = "false",
        .good = "pub fn f(x: bool) -> u8 { match x { true => 1, _ => 2 } }",
    },
    .{
        .bad = "pub fn f() -> u8 { loop { break false; } }",
        .code = "E0308",
        .token = "false",
        .good = "pub fn f() -> u8 { loop {} }",
    },
};

fn checkProgram(pair: Pair, valid: bool) !void {
    try checkEdition(pair, valid, .rust2024);
}

fn checkEdition(pair: Pair, valid: bool, edition: workspace.Edition) !void {
    const src = if (valid) pair.good else pair.bad;
    errdefer std.debug.print("source: {s}\n", .{src});
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSource(gpa, "example", src);
    defer ws.deinit(gpa);
    ws.crates.items(.edition)[0] = try ws.interner.intern(gpa, edition.name());
    try std.testing.expectEqual(0, ws.totalParseErrors());
    var res = try resolve.resolveWorkspace(gpa, &ws);
    defer res.deinit(gpa);
    var ctx = try typeck.checkWorkspace(gpa, &ws, &res);
    defer ctx.deinit(gpa);
    try run.check(gpa, &ws, &res, &ctx);
    errdefer for (ctx.diagnostics.items) |d| {
        std.debug.print("{s}:{d}:{d}: {s} {s}\n", .{ d.file, d.line, d.col, d.kind, d.message });
    };
    if (valid) {
        try std.testing.expectEqual(0, ctx.error_count);
        try std.testing.expectEqual(pair.bodies, ctx.bodies.total);
        try std.testing.expectEqual(pair.bodies, ctx.bodies.checked);
        return;
    }

    try std.testing.expectEqual(1, ctx.error_count);
    try std.testing.expectEqual(1, ctx.diagnostics.items.len);
    const d = ctx.diagnostics.items[0];
    try std.testing.expectEqualStrings(pair.code, d.kind);
    try std.testing.expectEqualStrings("<memory>", d.file);
    const start = std.mem.findLast(u8, src, pair.token) orelse return error.BadFixture;
    const line_start = if (std.mem.lastIndexOfScalar(u8, src[0..start], '\n')) |i| i + 1 else 0;
    try std.testing.expectEqual(1 + std.mem.countScalar(u8, src[0..start], '\n'), d.line);
    try std.testing.expectEqual(1 + start - line_start, d.col);
    try std.testing.expect(d.message.len > 0);
}

test "contextual words remain Rust local paths and method names" {
    inline for (.{ "with", "via", "using", "is", "linear" }) |name| {
        const decl = "pub struct S; impl S { fn " ++ name ++ "(&self) -> u32 { 1 } } ";
        const body = " { let " ++ name ++ " = x; " ++ name ++ "." ++ name ++ "() }";
        const pair = Pair{
            .good = decl ++ "pub fn f(x: S) -> u32" ++ body,
            .bad = decl ++ "pub fn f(x: S) -> bool" ++ body,
            .code = "E0308",
            .token = name,
            .bodies = 2,
        };
        for ([_]workspace.Edition{ .rust2015, .rust2018, .rust2021, .rust2024 }) |edition| {
            try checkEdition(pair, true, edition);
            try checkEdition(pair, false, edition);
        }
    }
}

test "body checker reports Rust codes at exact source locations and accepts valid counterparts" {
    var failures: usize = 0;
    for (cases) |pair| {
        for ([_]bool{ false, true }) |valid| {
            checkProgram(pair, valid) catch |err| {
                std.debug.print("body checker fixture failed: {s}\n", .{@errorName(err)});
                failures += 1;
            };
        }
    }
    try std.testing.expectEqual(0, failures);
}

test "body checker unknowns poison constraints and a verified snapshot preserves first reasons" {
    const a = std.testing.allocator;
    const src = "pub fn f() -> bool { let x = some::opaque(); x + 1 } pub fn g() -> u32 { 3 }";
    var ws = try workspace.Workspace.loadFromSource(a, "example", src);
    defer ws.deinit(a);
    var res = try resolve.resolveWorkspace(a, &ws);
    defer res.deinit(a);
    var dir = std.testing.tmpDir(.{});
    defer dir.cleanup();
    const Snapshot = @import("snapshot.zig").Snapshot;
    const snapshot = Snapshot{ .cache = .{ .a = a, .io = std.testing.io, .dir = dir.dir }, .key = .{ .crate_name = "test", .ver = "1", .content_blake3 = @import("../../cas.zig").hashRaw(src), .features_hash = @splat(0) } };
    for ([_]u32{ 0, 2 }) |hits| {
        var ctx = try typeck.checkWorkspace(a, &ws, &res);
        defer ctx.deinit(a);
        try std.testing.expectEqual(hits, try run.analyze(a, &ws, &res, &ctx, snapshot));
        try std.testing.expectEqual(0, ctx.error_count);
        try std.testing.expectEqual(1, ctx.bodies.checked);
        try std.testing.expectEqual(2, ctx.bodies.total);
        try std.testing.expectEqual(@as(?u32, 1), ctx.bodies.reasons.get("qualified call"));
    }
}

test "contextual method visibility follows the name token across editions" {
    const a = std.testing.allocator;
    const src =
        \\pub struct S;
        \\pub trait User { fn via(&self) -> bool; }
        \\impl User for S { fn via(&self) -> bool { true } }
        \\impl S { fn via(&self) -> u32 { 1 } }
        \\pub fn rust(s: S) -> bool { s.via() }
        \\pub fn blaze(s: S) -> u32 { s.via() }
    ;
    var ws = try workspace.Workspace.loadFromSource(a, "blaze_sysroot", src);
    defer ws.deinit(a);
    const origins = &ws.files.items(.origins)[0];
    try origins.record(a, std.mem.indexOf(u8, src, "impl S").?, .blaze);
    try origins.record(a, std.mem.indexOf(u8, src, "pub fn rust").?, .rust2018);
    try origins.record(a, std.mem.lastIndexOf(u8, src, "via").?, .blaze);
    var res = try resolve.resolveWorkspace(a, &ws);
    defer res.deinit(a);
    var ctx = try typeck.checkWorkspace(a, &ws, &res);
    defer ctx.deinit(a);
    try run.check(a, &ws, &res, &ctx);
    try std.testing.expectEqual(0, ctx.error_count);
    try std.testing.expectEqual(4, ctx.bodies.checked);
}

test "contextual syntax keeps named impls out of ordinary selection" {
    const a = std.testing.allocator;
    const src =
        \\trait Key { fn key(&self) -> u32; }
        \\struct S;
        \\impl Special: Key for S { fn key(&self) -> u32 { 7 } }
        \\fn f(x: S via Special, y: BTreeSet<S via Special>) -> u32 { x.key() }
    ;
    var ws = try workspace.Workspace.loadFromSource(a, "example", src);
    defer ws.deinit(a);
    try std.testing.expectEqual(0, ws.totalParseErrors());
    const ast = &ws.files.items(.ast)[0];
    try std.testing.expectEqual(1, ast.named_impls.count());
    try std.testing.expectEqual(2, ast.via_tokens.count());
    try std.testing.expect(std.mem.indexOfScalar(@import("../../front/parser/mod.zig").NodeTag, ast.nodes.items(.tag), .ty_via) != null);
    var res = try resolve.resolveWorkspace(a, &ws);
    defer res.deinit(a);
    try std.testing.expectEqual(0, res.trait_impls.items.len);
    try std.testing.expectEqual(0, res.item_trait_methods.count());
}

const witnessSource =
    \\trait Key { fn key(&self) -> u32; }
    \\struct S;
    \\impl Special: Key for S { fn key(&self) -> u32 { 7 } }
    \\impl S { fn key(&self) -> bool { true } }
;

test "contextual witness selects a method and satisfies a bound without leaking into S" {
    const src = witnessSource ++
        \\fn plain(x:S) -> bool { x.key() }
        \\fn selected(x:S via Special) -> u32 { x.key() }
        \\fn wrap(x:S) -> S via Special { x }
        \\fn unwrap(x:S via Special) -> S { x }
        \\fn need<T:Key>(x:T) {}
        \\fn bound(x:S via Special) { need(x) }
    ;
    try checkProgram(.{ .good = src, .bad = "", .token = "", .code = "", .bodies = 8 }, true);
}

fn expectBoth(src: []const u8, first: []const u8, second: []const u8) !void {
    const a = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSource(a, "example", src);
    defer ws.deinit(a);
    try std.testing.expectEqual(0, ws.totalParseErrors());
    var res = try resolve.resolveWorkspace(a, &ws);
    defer res.deinit(a);
    var ctx = try typeck.checkWorkspace(a, &ws, &res);
    defer ctx.deinit(a);
    try run.check(a, &ws, &res, &ctx);
    for (ctx.diagnostics.items) |d| {
        if (std.mem.indexOf(u8, d.message, first) != null and std.mem.indexOf(u8, d.message, second) != null) return;
    }
    std.debug.print("missing {s} and {s} in {s}\n", .{ first, second, src });
    for (ctx.diagnostics.items) |d| std.debug.print("{s}\n", .{d.message});
    return error.MissingDiagnostic;
}

test "contextual BTreeSet rejects both directions and reports both element types" {
    try expectBoth(witnessSource ++ "fn f(x:BTreeSet<S>) -> BTreeSet<S via Special> { x }", "BTreeSet<S>", "BTreeSet<S via Special>");
    try expectBoth(witnessSource ++ "fn f(x:BTreeSet<S via Special>) -> BTreeSet<S> { x }", "BTreeSet<S>", "BTreeSet<S via Special>");
}

test "contextual trait refusals name both sides" {
    inline for (.{ "Copy", "Drop", "Sized", "Send", "Sync", "Danger" }) |trait|
        try expectBoth("unsafe trait Danger {} struct S; impl Wrong: " ++ trait ++ " for S {} fn f(x:S via Wrong) {}", "Wrong", trait);
    try expectBoth(witnessSource ++ "struct Other; fn f(x:Other via Special) {}", "Other", "Special");
    try expectBoth("struct S; fn f(x:S via Missing) {}", "S", "Missing");
}

test "contextual scopes, capabilities and unchecked positions are explicitly refused" {
    try expectBoth("fn f() { with First, Second {} }", "First", "Second");
    try expectBoth("pub fn exported() -> _ { with First { 0 } }", "First", "exported");
    try expectBoth("trait Write {} struct File; impl Audited: Write for File using log: Log {}", "Audited", "log");
    try expectBoth(witnessSource ++ "fn f() { sort::<S via Special>(); }", "via", "not supported yet");
}

test "contextual code generation refuses a checked witness before lowering" {
    const a = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSource(a, "example", witnessSource ++ "fn f(x:S via Special) -> u32 { x.key() }");
    defer ws.deinit(a);
    var res = try resolve.resolveWorkspace(a, &ws);
    defer res.deinit(a);
    var ctx = try typeck.checkWorkspace(a, &ws, &res);
    defer ctx.deinit(a);
    try run.checkForEmission(a, &ws, &res, &ctx);
    try std.testing.expectEqual(1, ctx.error_count);
    try std.testing.expect(std.mem.indexOf(u8, ctx.diagnostics.items[0].message, "code generation") != null);
}
