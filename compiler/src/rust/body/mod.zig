//! Pass a fresh arena per body and a local type interner per worker.
const std = @import("std");
const ty = @import("../types/ty.zig");
const defs = @import("../names/defs.zig");
const tree = @import("../syntax/tree.zig");
const Symbols = @import("../symbols.zig").Symbols;
const typed = @import("typed.zig");
const Facts = @import("isolated.zig").Facts;
pub const lower = @import("lower/mod.zig").lower;
pub const check = @import("check/mod.zig").check;

pub const File = @import("isolated.zig").File;
pub fn isolated(a: std.mem.Allocator, file: *File, node: tree.Index, ts: ty.Types) !typed.Typed {
    var facts = try Facts.init(a, file, node);
    const b = try lower(a, &facts, facts.owner, file.crate.symbols);
    return check(a, ts, &file.q, &b, file.crate.source.tokens.edition);
}

test "rust.body source to erased columns and rustc UI codes" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const symbols = try a.create(Symbols);
    try symbols.init(a);
    const ts: ty.Types = .{ .global = try a.create(ty.Global), .local = try a.create(ty.Types.Local) };
    try ts.global.init(a);
    try ts.local.?.init(a);
    const cases = [_]struct { []const u8, ?typed.Code }{
        .{ "fn f() {}", null },
        .{ "fn f(x:i32)->i32 { let x = x+1; { let x = true; x; } x }", null },
        .{ "fn f(x:bool)->u8 { if x { 1 } else { 2 } }", null },
        .{ "fn f(x:u32)->u32 { if x==0 { return 1; } x*f(x-1) }", null },
        .{ "fn f(x:&[u8])->u8 { x[0] }", null },
        .{ "fn f(x:&[u8;3])->&[u8] { x }", null },
        .{ "fn f()->(i32,f64) { let n=1; let y=2.0; (n,y) }", null },
        .{ "fn f(x:(u8,bool))->u8 {let (n,_)=x; n}", null },
        .{ "fn f(x:bool)->i32 {match x { true=>1, false=>2 }}", null },
        .{ "fn f()->i32 {loop {break 1;}}", null },
        .{ "fn f(x:*const u8)->u8 {unsafe {*x}}", null },
        .{ "fn f(x:f32)->u8 {x as u8}", null },
        .{ "fn f()->i32 {true}", .mismatched_types },
        .{ "fn f(){f(1);}", .argument_count },
        .{ "fn f(x:bool)->bool {x+x}", .invalid_operand },
        .{ "fn f(x:i32){*x;}", .not_dereferencable },
        .{ "fn f(x:*const u8)->u8 {*x}", .needs_unsafe },
        .{ "fn f(x:bool)->i32 {match x {true=>1}}", .non_exhaustive },
        .{ "fn f(x:bool)->f32 {x as f32}", .invalid_cast },
        .{ "fn f(x:i32){x();}", .not_callable },
    };
    for (cases) |case| {
        errdefer std.debug.print("source: {s}\n", .{case[0]});
        const tokens = try @import("../syntax/source.zig").lex(a, symbols, case[0], .rust2024);
        const parsed = try @import("../syntax/parse.zig").parseFull(a, &tokens);
        try t.expectEqual(0, parsed.tree.errors.items.len);
        const src: defs.Source = .{ .tokens = tokens, .tree = parsed.tree, .from = .{ .file = "ui.rs" } };
        const node = parsed.tree.list(parsed.tree.as(.root, .none).items)[0];
        var file = try File.init(a, &src, symbols, ts.global);
        const out = try isolated(a, &file, node, ts);
        if (case[1]) |code| {
            try t.expectEqual(1, out.faults.len);
            try t.expectEqual(code, out.faults[0].code);
        } else {
            if (out.faults.len != 0) std.debug.print("{s}\n", .{@tagName(out.faults[0].code)});
            try t.expectEqual(0, out.faults.len);
            try t.expectEqual(out.expr_ty.len + 1, out.adjust_at.len);
            try t.expectEqual(out.adjusts.len, out.adjust_at[out.expr_ty.len]);
            for ([_][]const ty.Term{ out.expr_ty, out.local_ty, out.pat_ty, out.ty_nodes }) |col| for (col) |v| try t.expect(!v.isLocal() and !ts.flags(v).has_region and v != ty.Term.err);
        }
    }
}

test "rust.body expanded functions use item signatures" {
    const rust = @import("../mod.zig");
    if (comptime !@hasDecl(rust, "names") or !@hasDecl(rust, "items")) return error.SkipZigTest;
    const fixture = struct {
        fn read(_: std.mem.Allocator, _: []const u8) anyerror![]const u8 {
            return "macro_rules! inc { ($x:expr) => { $x + 1 } } fn add(x:u32)->u32 { inc!(x) } fn twice(x:u32)->u32 { add(add(x)) } struct Pair { x:u32, y:u32 } fn replace(p:Pair)->Pair { Pair { x:p.y, ..p } }";
        }
    };
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const symbols = try a.create(Symbols);
    try symbols.init(a);
    const ts: ty.Types = .{ .global = try a.create(ty.Global), .local = try a.create(ty.Types.Local) };
    try ts.global.init(a);
    try ts.local.?.init(a);
    const names = try rust.names.build(a, .{ .symbols = symbols, .id = @fromBackingInt(0), .name = "sample", .file = "lib.rs", .read = fixture.read, .edition = .rust2024 });
    try std.testing.expectEqual(0, names.faults().len);
    var db = try rust.items.Database(rust.names.Crate).init(a, symbols, ts.global, &.{&names}, &.{names.rows.len}, 1);
    var q = db.worker(a, 0);
    try q.buildIndex();
    var checked: usize = 0;
    for (db.definitions) |d| {
        if (q.kind(d) != .fn_) continue;
        const b = try lower(a, &names, d, symbols);
        const result = try check(a, ts, &q, &b, .rust2024);
        try std.testing.expectEqual(0, result.faults.len);
        checked += 1;
    }
    try std.testing.expectEqual(3, checked);
}
