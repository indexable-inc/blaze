const std = @import("std");
const ty = @import("../../types/ty.zig");
const T = ty.Term;

test "rust.body opaque signatures stay nominal while hidden types must prove bounds" {
    const rust = @import("../../mod.zig");
    const Symbols = @import("../../symbols.zig").Symbols;
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const symbols = try a.create(Symbols);
    try symbols.init(a);
    const ts: ty.Types = .{ .global = try a.create(ty.Global), .local = try a.create(ty.Types.Local) };
    try ts.global.init(a);
    try ts.local.?.init(a);
    const fixture = struct {
        fn read(_: std.mem.Allocator, _: []const u8) anyerror![]const u8 {
            return
            \\#[lang="sized"] trait S {}
            \\trait M {}
            \\impl M for bool {}
            \\fn good() -> impl M { true }
            \\fn bad() -> impl M { 1i32 }
            \\#[lang="pin"] struct Holder<T>(T);
            \\#[lang="Context"] struct Task;
            \\enum Step { #[lang="Ready"] Done(bool), #[lang="Pending"] Wait }
            \\#[lang="into_future"] fn start(x:bool)->bool { x }
            \\#[lang="poll"] fn advance(x: Holder<&mut bool>, t:&mut Task)->Step { loop{} }
            \\fn suspended() { let f = async |x: bool| x.await; }
            \\enum Route { #[lang="Continue"] Value(u32), #[lang="Break"] Stop(u32) }
            \\#[lang="branch"] fn branch_out(x:u32)->Route {loop{}}
            \\#[lang="from_output"] fn done(x:u32)->u8 {loop{}}
            \\#[lang="from_residual"] fn residual(x:u32)->u8 {loop{}}
            \\fn routed(x:u32)->(u8,u8) { (try { x? },0) }
            ;
        }
    };
    const names = try rust.names.build(a, .{
        .symbols = symbols,
        .id = @fromBackingInt(0),
        .name = "sample",
        .file = "lib.rs",
        .read = fixture.read,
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
    var checked: usize = 0;
    for (db.definitions) |d| {
        if (q.kind(d) != .fn_ or q.langOf(d) != null) continue;
        const b = try @import("../../body/lower/mod.zig").lower(a, &names, d, symbols);
        const result = try @import("../../body/check/mod.zig").check(a, ts, &q, &b);
        if (std.mem.eql(u8, q.text(q.name(d)), "routed")) {
            try t.expectEqual(0, result.faults.len);
            for (b.exprs) |node| if (node == .return_) return error.ResidualEscapedTryBlock;
            checked += 1;
            continue;
        }
        if (std.mem.eql(u8, q.text(q.name(d)), "suspended")) {
            try t.expectEqual(0, result.faults.len);
            try t.expectEqual(1, result.closures.len);
            const cl = result.closures[0];
            try t.expectEqual(T.bool, cl.task[0].return_ty);
            const run = ts.items(ts.get(cl.signature.sig).sig.tys);
            try t.expectEqual(cl.def, ts.get(run[1].term()).coroutine.def);
            checked += 1;
            continue;
        }
        const sig = ts.get((try q.signature(d)).sig).sig;
        const alias = ts.get(ts.items(sig.tys)[0].term()).alias;
        try t.expect(alias.kind == .opaque_);
        if (std.mem.eql(u8, q.text(q.name(d)), "bad")) {
            try t.expectEqual(1, result.faults.len);
            try t.expect(result.faults[0].code == .unsatisfied_bound);
            try t.expectEqual(0, result.opaque_defs.len);
        } else {
            try t.expectEqual(0, result.faults.len);
            try t.expectEqual(1, result.opaque_defs.len);
            try t.expectEqual(alias.def, result.opaque_defs[0].def);
            try t.expectEqual(T.bool, result.opaque_defs[0].ty);
        }
        checked += 1;
    }
    try t.expectEqual(4, checked);
}
