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
    const names = try rust.names.build(a, .{
        .symbols = symbols,
        .id = @fromBackingInt(0),
        .name = "sample",
        .file = "flow.rs",
        .read = Input.read,
        .edition = .rust2024,
    });
    try t.expectEqual(0, names.faults().len);
    var db = try rust.items.Database(rust.names.Crate).init(
        a,
        symbols,
        ts.global,
        &.{&names},
        &.{names.rows.len},
        1,
        &rust.mono.above,
    );
    var q = db.worker(a, 0);
    try q.buildIndex();
    const h = try rust.body.lower(a, &names, names.children(names.table.root)[0], symbols);
    const checked = try rust.body.check(a, ts, &q, &h);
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
    const names = try rust.names.build(a, .{
        .symbols = symbols,
        .id = @fromBackingInt(0),
        .name = "sample",
        .file = "flow.rs",
        .read = Input.read,
        .edition = .rust2024,
    });
    try t.expectEqual(0, names.faults().len);
    var db = try rust.items.Database(rust.names.Crate).init(
        a,
        symbols,
        ts.global,
        &.{&names},
        &.{names.rows.len},
        1,
        &rust.mono.above,
    );
    var q = db.worker(a, 0);
    try q.buildIndex();
    for (names.children(names.table.root)[0..2], [_]usize{ 2, 3 }) |owner, expected| {
        const h = try rust.body.lower(a, &names, owner, symbols);
        const checked = try rust.body.check(a, ts, &q, &h);
        try t.expectEqual(0, checked.faults.len);
        const sig = try q.signature(owner);
        const terms = ts.items(ts.get(sig.sig).sig.tys);
        var cache: rust.flow.Cache = .{};
        const result = try rust.flow.runWithItems(
            a,
            ts,
            &q,
            &cache,
            &h,
            &checked,
            terms[terms.len - 1].term(),
            .rust2024,
            true,
        );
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

test "rust.flow a head borrowing a guard names the guard, a vector of integers can stay" {
    const std = @import("std");
    const rust = @import("../../mod.zig");
    const programs = @import("../programs.zig");
    // Give the language items Rust receivers. The reduced alloc crate also distinguishes
    // the vector from the guard with a user-defined destructor.
    const Alloc = struct {
        fn read(_: std.mem.Allocator, _: []const u8) anyerror![]const u8 {
            return programs.items ++
                \\#[lang="copy"] pub trait Copy {}
                \\impl Copy for i32 {}
                \\#[lang="drop"] pub trait Drop { fn drop(&mut self); }
                \\#[lang="drop_glue"] pub fn glue<T:PointeeSized>(_: &mut T) {}
                \\#[lang="global_alloc_ty"] pub struct Global;
                \\pub mod vec {
                \\    pub struct Vec<T,A>(pub T,pub A);
                \\    impl<T,A> super::Drop for Vec<T,A> { fn drop(&mut self) {} }
                \\}
                \\use vec::Vec;
                \\pub struct Iter<'a>(&'a i32);
                \\impl Vec<i32,Global> { pub fn iter(&self)->Iter<'_> { Iter(&self.0) } }
                \\pub enum Step { #[lang="Some"] More(i32), #[lang="None"] End }
                \\#[lang="into_iter"] pub fn start<'a>(x:Iter<'a>)->Iter<'a> { x }
                \\#[lang="next"] pub fn next(x:&mut Iter<'_>)->Step { Step::More(*x.0) }
                \\pub struct Guard { pub state:i32, pub items:Vec<i32,Global> }
                \\impl Drop for Guard { fn drop(&mut self) { self.state=0; } }
                \\pub fn make()->Vec<i32,Global> { Vec(1,Global) }
                \\pub fn lock()->Guard { Guard { state:1, items:make() } }
            ;
        }
    };
    const Case = struct { body: []const u8, rejected: bool };
    for ([_]Case{
        .{ .body = "match move lock().state { ref n => *n }", .rejected = true },
        .{ .body = "match move lock().items { items => items.0 }", .rejected = true },
        .{ .body = "for x in lock().items.iter() { return x; } 0", .rejected = true },
        .{ .body = "let g=lock(); for x in g.items.iter() { return x; } 0", .rejected = false },
        .{ .body = "for x in make().iter() { return x; } 0", .rejected = false },
    }) |case| {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var session = try rust.session.Session.init(a, &.{});
        const dep = try session.add(.{
            .symbols = session.symbols,
            .id = @fromBackingInt(0),
            .name = "alloc",
            .file = "lib.rs",
            .read = Alloc.read,
            .edition = .rust2024,
        });
        const src = try std.mem.concat(a, u8, &.{ "#![no_main] use dep::*; fn f()->i32 { ", case.body, " }" });
        var product: rust.mono.Product = .{};
        errdefer std.debug.print("{s}\n", .{src});
        const c = try rust.compile.add(&session, src, &product, .blaze2027, &.{.{ .name = "dep", .crate = dep }});
        var db = try session.queries(1);
        const report = try rust.check.program(
            a,
            std.testing.allocator,
            &db,
            &.{.{ .crate = c }},
            .{},
            null,
            .flow,
            null,
        );
        errdefer for (report.faults) |fault| std.debug.print("{s} {any}\n", .{ fault.reason, fault.codes });
        try std.testing.expect(report.bodies != 0);
        try std.testing.expectEqual(@as(u8, @intFromBool(case.rejected)), report.status());
        if (!case.rejected) continue;
        var found = false;
        for (report.faults) |fault| {
            if (fault.cause == .cut) continue;
            try std.testing.expect(fault.codes.len != 0);
            try std.testing.expectEqual(
                @backingInt(@import("../../flow/fault.zig").Code.head_temporary),
                fault.codes[0],
            );
            try std.testing.expectEqualStrings("lock()", fault.left);
            const at = fault.at orelse return error.MissingLocation;
            const tokens = at.crate.view(at.place.buffer).tokens;
            try std.testing.expectEqualStrings(
                "lock",
                at.crate.text(tokens.text.at(at.token orelse return error.MissingToken)),
            );
            found = true;
        }
        try std.testing.expect(found);
    }
}

test "rust.flow a switch tests a constant's number as it tests a literal's" {
    const std = @import("std");
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    for ([_][]const u8{ "(-1,true)", "LOW" }) |pattern| {
        const text = try std.fmt.allocPrint(
            a,
            "fn f(x:(i8,bool))->u8{{match x {{{s}=>1,_=>0}}}} const LOW:(i8,bool)=(-1,true); #[lang=\"sized\"] trait S{{}} #[lang=\"copy\"] trait C{{}}",
            .{pattern},
        );
        const body = (try (try @import("../flow.zig").single(a, text)).out).body;
        for (body.blocks) |block| {
            if (block.terminator != .switch_int) continue;
            try t.expectEqual(0xff, body.targets[block.terminator.switch_int.targets.start].value);
            break;
        } else return error.MissingSwitch;
    }
}

test "rust.flow a guard behind ranges that share no number is made once, also where one of them crosses zero" {
    const std = @import("std");
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var guards: [3]usize = @splat(0);
    for ([_][]const u8{ "0..=1|5", "-1..=1|5", "-1..=5|5" }, &guards) |pattern, *n| {
        const text = try std.fmt.allocPrint(
            a,
            "fn f(x:i32)->u8{{match x {{{s} if g()=>1,_=>0}}}} fn g()->bool{{true}} " ++
                "#[lang=\"sized\"] trait S{{}} #[lang=\"copy\"] trait C{{}}",
            .{pattern},
        );
        const body = (try (try @import("../flow.zig").single(a, text)).out).body;
        for (body.blocks) |block| n.* += @intFromBool(block.terminator == .call);
    }
    try t.expectEqualSlices(usize, &.{ 1, 1, 2 }, &guards);
}
