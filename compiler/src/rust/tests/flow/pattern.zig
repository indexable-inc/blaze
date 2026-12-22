const ty = @import("../../types/ty.zig");

test "rust.flow tuple bindings retain both locals and select the declared fields" {
    const std = @import("std");
    const rust = @import("../../mod.zig");
    const t = std.testing;
    const Input = struct {
        fn read(_: std.mem.Allocator, _: []const u8) anyerror![]const u8 {
            return "fn f(pair:(u8,bool))->u8 {let (x,y)=pair; if y{x}else{0}}";
        }
    };
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const symbols = try a.create(rust.names.Symbols);
    try symbols.init(a);
    const ts: ty.Types = .{ .global = try a.create(ty.Global), .local = try a.create(ty.Types.Local) };
    try ts.global.init(a);
    try ts.local.?.init(a);
    const names = try rust.names.build(a, .{ .symbols = symbols, .id = @fromBackingInt(0), .name = "sample", .file = "flow.rs", .read = Input.read, .edition = .rust2024 });
    try t.expectEqual(0, names.faults().len);
    var db = try rust.items.Database(rust.names.Crate).init(a, symbols, ts.global, &.{&names}, &.{names.rows.len}, 1, &rust.mono.above);
    var q = db.worker(a, 0);
    try q.buildIndex();
    const h = try rust.body.lower(a, &names, names.children(names.table.root)[0], symbols);
    const checked = try rust.body.check(a, ts, &q, &h, .rust2024);
    try t.expectEqual(0, checked.faults.len);
    var cache: rust.flow.Cache = .{};
    const result = try rust.flow.runWithItems(a, ts, &q, &cache, &h, &checked, .prim(.u8), .rust2024, true);
    try t.expect(result == .body);
    var fields: usize = 0;
    for (result.body.statements) |stmt| {
        if (stmt != .assign or stmt.assign.value != .use or stmt.assign.value.use != .copy) continue;
        const path = result.body.projection(stmt.assign.value.use.copy);
        if (path.len == 0) continue;
        try t.expectEqual(1, path.len);
        try t.expectEqual(fields, path[0].field.index);
        try t.expectEqual(if (fields == 0) ty.Ty.prim(.u8) else ty.Ty.bool, path[0].field.ty);
        fields += 1;
    }
    try t.expectEqual(2, fields);
}

test "rust.flow for head and question mark branch through language items" {
    const std = @import("std");
    const rust = @import("../../mod.zig");
    const t = std.testing;
    const Input = struct {
        fn read(_: std.mem.Allocator, _: []const u8) anyerror![]const u8 {
            return
            \\fn walk(x:u32){for y in x {if y==0 {continue;} break;}}
            \\fn route(x:u32)->(u8,u8){(try { x? },0)}
            \\#[lang="sized"] trait S {}
            \\#[lang="copy"] trait C {}
            \\#[lang="drop"] trait D {} #[lang="drop_glue"] fn drop_glue<T>(_: &mut T) {}
            \\enum Step { #[lang="Some"] More(u32), #[lang="None"] End }
            \\#[lang="into_iter"] fn start(x:u32)->u32{x}
            \\#[lang="next"] fn advance(x:&mut u32)->Step{loop{}}
            \\enum Route { #[lang="Continue"] Value(u32), #[lang="Break"] Stop(u32) }
            \\#[lang="branch"] fn split(x:u32)->Route {loop{}}
            \\#[lang="from_output"] fn finish(x:u32)->u8 {loop{}}
            \\#[lang="from_residual"] fn failure(x:u32)->u8 {loop{}}
            ;
        }
    };
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const symbols = try a.create(rust.names.Symbols);
    try symbols.init(a);
    const ts: ty.Types = .{ .global = try a.create(ty.Global), .local = try a.create(ty.Types.Local) };
    try ts.global.init(a);
    try ts.local.?.init(a);
    const names = try rust.names.build(a, .{ .symbols = symbols, .id = @fromBackingInt(0), .name = "sample", .file = "flow.rs", .read = Input.read, .edition = .rust2024 });
    try t.expectEqual(0, names.faults().len);
    var db = try rust.items.Database(rust.names.Crate).init(a, symbols, ts.global, &.{&names}, &.{names.rows.len}, 1, &rust.mono.above);
    var q = db.worker(a, 0);
    try q.buildIndex();
    for (names.children(names.table.root)[0..2], [_]usize{ 2, 3 }) |owner, expected| {
        const h = try rust.body.lower(a, &names, owner, symbols);
        const checked = try rust.body.check(a, ts, &q, &h, .rust2024);
        try t.expectEqual(0, checked.faults.len);
        const sig = try q.signature(owner);
        const terms = ts.items(ts.get(sig.sig).sig.tys);
        var cache: rust.flow.Cache = .{};
        const result = try rust.flow.runWithItems(a, ts, &q, &cache, &h, &checked, terms[terms.len - 1].term(), .rust2024, true);
        try t.expect(result == .body);
        var calls: usize = 0;
        for (result.body.blocks) |block| {
            if (block.terminator == .call) calls += 1;
        }
        try t.expectEqual(expected, calls);
        for (result.body.statements) |stmt| {
            if (stmt == .assign and stmt.assign.value == .discriminant) break;
        } else return error.MissingDiscriminant;
    }
}
