//! `using` parameters come last in a signature, and no caller writes them: a
//! call takes each from the values that `with name = value` and the caller's
//! own `using` clause put in scope, by type. As a value (`fn(A, &Log)`,
//! `F: Fn(A, &Log)`) a function shows them as ordinary parameters.
const std = @import("std");
const ty = @import("../../types/ty.zig");
const fold = @import("../../types/fold.zig");
const h = @import("../../body/hir.zig");
const Def = @import("../../ids.zig").Def;
const eq = @import("../../types/relate.zig").eq;
const ops = @import("../../body/check/ops.zig");
const T = ty.Term;

pub fn supported(comptime C: type) bool {
    return @hasField(@typeInfo(C).pointer.child, "given");
}

/// The rows of `call` in a list sorted by call.
pub fn of(rows: anytype, call: h.Expr) @TypeOf(rows) {
    const Row = @typeInfo(@TypeOf(rows)).pointer.child;
    const range = std.sort.equalRange(Row, rows, call, struct {
        fn order(key: h.Expr, row: Row) std.math.Order {
            return std.math.order(@backingInt(key), @backingInt(row.call));
        }
    }.order);
    return rows[range[0]..range[1]];
}

/// How many of the last parameters of `d` no caller writes.
pub fn implicit(c: anytype, d: Def) !u32 {
    return if (comptime supported(@TypeOf(c))) (try c.q.signature(d)).implicit else 0;
}

/// Takes the last parameters of a call from its scope.
pub fn fill(c: anytype, call: h.Expr, params: []const ty.Arg) !void {
    if (comptime !supported(@TypeOf(c))) return;
    const rows = of(c.b.capabilities, call);
    const taken = try c.a.alloc(bool, rows.len);
    @memset(taken, false);
    for (params) |param| {
        const i = try find(c, call, param.term(), rows) orelse return c.fault(call, .missing_capability, param.term(), .err);
        // One value cannot stand for two parameters: the callee tells them apart.
        if (taken[i]) return c.fault(call, .ambiguous_capability, param.term(), .err);
        taken[i] = true;
        try c.given.append(c.a, .{ .call = call, .value = rows[i].value });
        const own = try c.expr(rows[i].value, null);
        const p = c.ts.get(c.table.shallow(param.term()));
        var from = own;
        if (p == .ref and c.ts.tag(own) != .ref) {
            from = try ops.reference(c.ts, own, p.ref.mutability);
            try c.adjust(rows[i].value, .{ .borrow = .{ .mutability = p.ref.mutability, .two_phase = false } }, from);
        }
        _ = try ops.coerce(c, rows[i].value, from, param.term());
    }
    // An expression that no parameter takes is never evaluated.
    for (rows, taken) |row, used| if (!used) {
        c.expr_ty[@backingInt(row.value)] = .unit;
    };
}

/// Rows go from the innermost scope out; the first scope with a match decides.
fn find(c: anytype, call: h.Expr, param: T, rows: anytype) !?usize {
    var found: ?usize = null;
    for (rows, 0..) |row, i| {
        if (found) |j| if (rows[j].scope != row.scope) return j;
        const local = c.b.exprs[@backingInt(row.value)].local;
        if (!try fits(c, param, c.local_ty[@backingInt(local)])) continue;
        if (found != null) return c.fault(call, .ambiguous_capability, param, .err);
        found = i;
    }
    return found;
}

fn fits(c: anytype, param: T, value: T) !bool {
    const a = c.table.shallow(param);
    const b = c.table.shallow(value);
    const x = c.ts.get(a);
    const y = c.ts.get(b);
    if (x != .ref and y == .ref) return false;
    if (x == .ref and y == .ref and x.ref.mutability == .mut and y.ref.mutability == .not) return false;
    const snap = c.table.snapshot();
    defer c.table.rollback(snap);
    return eq(&c.table, if (x == .ref) x.ref.ty else a, if (y == .ref) y.ref.ty else b);
}

const prelude = " #[lang=\"copy\"] trait Copy{} impl Copy for i32{} #[lang=\"drop\"] trait Drop{fn drop(&mut self);}" ++
    " struct Log(i32); struct Net(i32); fn read(x:i32)->i32 using log:&Log{log.0} fn both(x:i32)->i32 using log:&Log, net:&Net{read(net.0)}" ++
    " fn set(x:i32) using log:&mut Log{log.0=x;} fn eat() using log:Log{} struct S; impl S{fn m(&self,x:i32)->i32 using log:&Log{read(x)}}" ++
    " trait Tr{fn t(&self)->i32 using log:&Log;} impl Tr for S{fn t(&self)->i32 using log:&Log{read(0)}} fn deep<X:Tr>(x:&X)->i32 using log:&Log{x.t()}";

test "rust.ext_types a using parameter comes from its scope or is refused" {
    const mono = @import("../../mono/mod.zig");
    const head = mono.fixture[0..comptime std.mem.indexOf(u8, mono.fixture, "fn leaf").?];
    for ([_]struct { []const u8, ?[]const u8 }{
        .{ "fn f()->i32{let l=Log(1); with log=l{read(0)}}", null },
        .{ "fn f()->i32{read(0)}", "missing_capability &Log" },
        .{ "fn f()->i32{let log=Log(1); read(0)}", "missing_capability &Log" },
        .{ "fn f()->i32{let l=Log(1); read(0,&l)}", "argument_count" },
        .{ "fn f()->i32{let l=Net(1); with net=l{read(0)}}", "missing_capability &Log" },
        .{ "fn f()->i32{with a=Log(1),b=Log(2){read(0)}}", "ambiguous_capability &Log" },
        .{ "fn f()->i32{with a=Log(1){two()}} fn two()->i32 using a:&Log,b:&Log{a.0}", "ambiguous_capability &Log" },
        // The scope ends with its block.
        .{ "fn f()->i32{let x=with a=Log(1){read(0)}; read(0)}", "missing_capability &Log" },
        // Reading is not writing.
        .{ "fn f()->i32{let l=Log(1); with log=&l{set(2)} 0}", "missing_capability &mut Log" },
        .{ "fn f()->i32{with log=Log(1){set(2)} 0}", "borrow_mut" },
        .{ "fn f()->i32{with log=Log(1){eat(); eat()} 0}", "moved" },
        .{ "fn f()->i32{let l=Log(1); with log=l{read(0)}; l.0}", "moved" },
        .{ "fn f()->i32{with log=Log(1){inner()}} fn inner()->i32{read(0)}", "missing_capability &Log" },
        .{ "fn f()->i32{let p:fn(i32)->i32=read; 0}", "mismatched_types" },
    }) |case| {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var out: mono.Product = .{};
        errdefer std.debug.print("{s}\n{?s}\n", .{ case[0], out.fault });
        const r = mono.singleEdition(a, try std.mem.concat(a, u8, &.{ head, case[0], prelude, main }), null, &out, .blaze);
        if (case[1]) |want| {
            if (r) |_| return error.Accepted else |_| {}
            try std.testing.expect(std.mem.startsWith(u8, out.fault orelse "", want));
        } else try r;
    }
}

const main = " #[unsafe(no_mangle)] pub extern \"C\" fn main()->i32{ f() }";

test "rust.ext_types a using parameter runs with the value in scope" {
    const run = @import("../../code/dispatch.zig").expectSourceIn;
    inline for (.{ .blaze, .rust2024 }) |edition| for ([_]struct { []const u8, i32 }{
        .{ "fn f()->i32{with log=Log(7){read(0)}}", 7 },
        .{ "fn f()->i32{let l=Log(7); let a=with log=&l{read(0)}; l.0}", 7 },
        .{ "fn f()->i32{with log=Log(7),net=Net(4){both(0)}}", 7 },
        .{ "fn f()->i32{with log=Log(7){with log=Log(8){read(0)}}}", 8 },
        .{ "fn f()->i32{with log=Log(7){with net=Net(8){both(0)}}}", 7 },
        .{ "fn f()->i32{let mut l=Log(7); with log=&mut l{set(3); set(5)}; l.0}", 5 },
        .{ "fn f()->i32{with mut log=Log(7){set(9); read(0)}}", 9 },
        .{ "fn f()->i32{let s=S; with log=Log(6){s.m(1)}}", 6 },
        .{ "fn f()->i32{let s=S; with log=Log(6){deep(&s)}}", 6 },
        .{ "fn f()->i32{with log=Log(6){let g=|x:i32|read(x); g(1)}}", 6 },
    }) |case| {
        errdefer std.debug.print("{s}\n", .{case[0]});
        var buf: [4096]u8 = undefined;
        try run(edition, try std.fmt.bufPrint(&buf, "{s}{s}", .{ case[0], prelude }), case[1]);
    };
    try run(.rust2024, "fn f()->i32{at(read)} fn at(p:fn(i32,&Log)->i32)->i32{let l=Log(3); p(0,&l)}" ++ prelude, 3);
}

test "rust.ext_types using and with are refused by name where they have no meaning" {
    const items = @import("../../types/solve/source_test.zig").items;
    const log = " #[lang=\"sized\"] trait Sized{} struct S; struct Log; trait Tr{fn t(&self) using log:&Log;} impl Tr for S";
    try std.testing.expectEqual(null, try items("fn f(){}" ++ log ++ "{fn t(&self) using log:&Log{}}"));
    for ([_][]const u8{ "{fn t(&self,log:&Log){}}", "{fn t(&self){}}" }, [_][]const u8{
        "the trait and the impl hide different parameters behind `using`", "E0050",
    }) |body, want| {
        var buf: [1024]u8 = undefined;
        try std.testing.expectEqualStrings(want, (try items(try std.fmt.bufPrint(&buf, "fn f(){{}}{s}{s}", .{ log, body }))).?);
    }
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var symbols: @import("../../symbols.zig").Symbols = undefined;
    try symbols.init(a);
    for ([_][2][]const u8{
        .{ "fn f(){with W{g()}}", "choosing an impl by scope needs the blaze edition; write `T via W`" },
        .{ "impl W:Tr for S using log:&Log{}", "an impl cannot take a capability yet; keep it in a field of the type" },
        .{ "extern \"C\"{fn f(x:i32,...) using log:&Log;}", "a function takes either `...` or `using` parameters" },
    }) |case| {
        const tokens = try @import("../../syntax/source.zig").lex(a, &symbols, case[0], .rust2024);
        const tree = (try @import("../../syntax/parse.zig").parseFull(a, &tokens)).tree;
        try std.testing.expectEqualStrings(case[1], if (tree.errors.items.len == 0) "accepted" else tree.errors.items[0].message);
    }
}
