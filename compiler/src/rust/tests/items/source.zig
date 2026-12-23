const std = @import("std");
const t = std.testing;
const items = @import("../../items/mod.zig");
const ty = @import("../../types/ty.zig");

test "rust.items overlap relies only on impls that no other crate may add" {
    const Session = @import("../../session.zig").Session;
    const Input = struct {
        const Case = struct { source: []const u8, fault: ?[]const u8 = null };
        const cases = [_]Case{
            .{ .source = "trait B {} struct W; impl<T:dep::A> B for T {} impl B for W {}" },
            .{ .source = "trait B {} struct W<T>(T); impl<T:dep::A> B for T {} impl<U> B for W<U> {}" },
            .{ .source = "trait B {} impl<T:dep::A+dep::F> B for T {} impl B for u8 {}" },
            .{ .source = "trait B {} impl<T:dep::A> B for T {} impl B for u8 {}", .fault = "E0119" },
            .{ .source = "trait B {} impl<T:dep::F> B for T {} impl B for u8 {}" },
            // The crate below cannot tell, but it is not asked.
            .{ .source = "struct W; struct X; impl dep::E<X> for W {}" },
            // A downstream crate may write `P<Theirs> for W`.
            .{ .source = "trait B<X> {} struct W; impl<X,T:dep::P<X>> B<X> for T {} impl<X> B<X> for W {}", .fault = "E0119" },
            .{ .source = "trait B {} struct W; impl dep::I for W { type O=u8; } impl<T:dep::I<O=u16>> B for T {} impl B for W {}" },
            .{ .source = "trait B {} struct W; impl<T> B for T where <T as dep::I>::O:B, T:dep::I {} impl B for W {}" },
            .{ .source = "trait B {} impl<T:dep::I<O=u16>> B for T {} impl B for u8 {}", .fault = "E0119" },
            .{ .source = "trait B {} struct W<T>(T); impl<T> dep::I for W<T> { type O=u8; } impl<T:dep::I<O=u16>> B for T {} impl<U> B for W<U> {}" },
            .{ .source = "trait B {} struct W<T>(T); impl<T> dep::I for W<T> { type O=T; } impl<T:dep::I<O=u16>> B for T {} impl<U> B for W<U> {}", .fault = "E0119" },
            // One goal down it is the same rule.
            .{ .source = "trait B {} trait C {} impl<T:dep::A> C for T {} impl<T:C> B for T {} impl B for u8 {}", .fault = "E0119" },
            .{ .source = "trait B {} trait C {} struct W; impl<T:dep::A> C for T {} impl<T:C> B for T {} impl B for W {}" },
            .{ .source = "trait B {} trait C {} impl C for u16 {} impl<T:C> B for T {} impl B for u8 {}" },
            // An impl that is there keeps nothing apart either if another crate could have had it.
            .{ .source = "trait B {} impl<T:dep::I<O=u16>> B for T {} impl B for dep::V {}", .fault = "E0119" },
            .{ .source = "trait B {} trait C {} impl<T:dep::I<O=u16>> C for T {} impl<T:C> B for T {} impl B for dep::V {}", .fault = "E0119" },
        };
        threadlocal var source: []const u8 = "";
        fn read(_: std.mem.Allocator, file: []const u8) ![]const u8 {
            if (std.mem.eql(u8, file, "a.rs")) return "#[lang=\"sized\"] #[fundamental] pub trait S {} pub trait A {} #[fundamental] pub trait F {} pub trait P<X> {} pub trait I { type O; } pub struct V; impl I for V { type O=u8; } pub trait E<K> {} impl<Q:A,K> E<K> for Q {}";
            return source;
        }
    };
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    for (Input.cases) |case| {
        Input.source = case.source;
        var s = try Session.init(a, &.{});
        const dep = try s.add(.{ .symbols = s.symbols, .id = @fromBackingInt(0), .file = "a.rs", .name = "dep", .read = Input.read, .edition = .rust2021 });
        const root = try s.add(.{ .symbols = s.symbols, .id = @fromBackingInt(1), .file = "b.rs", .name = "input", .read = Input.read, .edition = .rust2021, .deps = &.{.{ .name = "dep", .crate = dep }} });
        try t.expectEqual(0, root.faults().len);
        var db = try s.queries(1);
        var q = db.worker(a, 0);
        errdefer std.debug.print("{s}\n", .{case.source});
        try q.buildIndex();
        for (db.definitions) |d| {
            if (q.kind(d) == .impl) items.check.coherence(&q, d) catch |err| if (err != error.Reported) return err;
        }
        try t.expectEqual(@as(usize, if (case.fault == null) 0 else 1), q.faults.items.len);
        if (case.fault) |fault| try t.expectEqualStrings(fault, q.text(q.faults.items[0].reason));
    }
}

test "rust.items infer inline constant types from the enclosing body" {
    const Session = @import("../../session.zig").Session;
    const Input = struct {
        fn read(_: std.mem.Allocator, _: []const u8) ![]const u8 {
            return "fn f()->u16 { const { 3 } } fn g()->bool { const { 3 } }";
        }
    };
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var s = try Session.init(a, &.{});
    const root = try s.add(.{ .symbols = s.symbols, .id = @fromBackingInt(0), .file = "input.rs", .name = "input", .read = Input.read, .edition = .rust2021 });
    try t.expectEqual(0, root.faults().len);
    var db = try s.queries(1);
    var q = db.worker(a, 0);
    errdefer for (q.faults.items) |f| std.debug.print("{s}\n", .{q.text(f.reason)});
    try q.buildIndex();
    var count: usize = 0;
    for (db.definitions) |d| {
        if (q.kind(d) != .anon_const) continue;
        if (count == 0) {
            try t.expectEqual(ty.Term.prim(.u16), try q.typeOf(d));
        } else try t.expectError(error.Reported, q.typeOf(d));
        count += 1;
    }
    try t.expectEqual(2, count);
}
