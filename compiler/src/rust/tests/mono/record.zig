//! Instances that programs above one library share. `Product.compare` makes each of them in the program too, where
//! its impls are known, and refuses the program at a difference.
const std = @import("std");
const t = std.testing;
const mono = @import("../../mono/mod.zig");
const compile = @import("../../compile.zig");
const record = @import("../../mono/record.zig");
const session = @import("../../session.zig");
const bodies = @import("../../body/mod.zig");
const names = @import("../../names/crate.zig");
const Budget = @import("../../../fast/budget.zig").Budget;
const A = std.mem.Allocator;
const S = []const u8;

/// Every way in which a type, trait or impl of a program could reach an instance that does not name it.
const shared =
    \\#[lang="sized"] pub trait Sized {} #[lang="copy"] pub trait Duplicable {} impl Duplicable for i32 {} impl<T:?Sized> Duplicable for &T {}
    \\#[lang="drop"] pub trait Dispose { fn drop(&mut self); }
    \\#[lang="drop_glue"] fn drop_glue<T:?Sized>(_: &mut T) {}
    \\#[lang="legacy_receiver"] pub trait Receiver {} impl<T:?Sized> Receiver for &T {}
    \\#[lang="owned_box"] #[fundamental] pub struct Own<T>(pub T);
    \\pub auto trait Plain {}
    \\pub trait Rank { fn rank(&self)->i32; }
    \\impl<T> Rank for T { default fn rank(&self)->i32 {1} }
    \\impl Rank for i32 { fn rank(&self)->i32 {*self} }
    \\pub trait Size { fn size(&self)->i32; }
    \\impl Size for i32 { fn size(&self)->i32 {2} } impl Size for u8 { fn size(&self)->i32 {3} }
    \\impl<'a> Size for &'a i32 { fn size(&self)->i32 {4} } impl Size for Own<i32> { fn size(&self)->i32 {5} }
    \\pub fn rank<T>(x:T)->i32 { x.rank() }
    \\pub fn size<T:Size>(x:T)->i32 { x.size() }
    \\pub fn plain<T:Plain>(_:T)->i32 { 6 }
    \\pub fn hidden()->impl Size { 7i32 }
    \\pub fn seen()->i32 { size(hidden()) }
    \\static TABLE:[i32;3]=[7,8,9];
    \\pub fn at(i:usize)->i32 { TABLE[i] + size(TABLE[0]) + rank(3u8) + rank(20) }
    \\#[lang="panic_bounds_check"] fn bounds(_:usize,_:usize)->!{loop{}}
    \\pub fn each()->i32 { let n=5; size(n) + size(&5i32) + size(Own(6)) + size(1u8) + rank(&5i32) + rank(Own(6)) + plain(1u8) + seen() + at(1) }
;
/// What `each` returns.
const each = 2 + 4 + 5 + 3 + 1 + 1 + 6 + 2 + (8 + 2 + 1 + 20);

/// A crate that programs use beside the library, with instances that name it, the library or a program.
const middle =
    \\#![no_core] use entry::*; pub struct M(pub i32);
    \\impl Size for M { fn size(&self)->i32 {self.0} } impl Rank for M { fn rank(&self)->i32 {self.0+1} }
    \\pub trait Near { fn near(&self)->i32; } impl<T:Size> Near for T { default fn near(&self)->i32 {self.size()} } impl Near for M { fn near(&self)->i32 {50} }
    \\pub fn near<T:Near>(x:T)->i32 { x.near() }
    \\static HERE:[i32;2]=[40,41];
    \\pub fn middle()->i32 { size(M(10)) + rank(M(20)) + rank(Own(M(1))) + near(M(1)) + near(5u8) + HERE[1] + plain(M(3)) + at(1) }
;
/// What `middle` returns.
const whole = 10 + 21 + 1 + 50 + 3 + 41 + 6 + 31;

const Library = struct {
    arena: std.heap.ArenaAllocator,
    front: session.Session,
    db: session.Database,
    /// `middle` and what programs share about it, if they use it.
    beside: ?*const names.Crate = null,
    common: ?*record.Common = null,

    fn init(l: *Library, source: S, lanes: u32) !void {
        l.* = .{ .arena = .init(t.allocator), .front = undefined, .db = undefined };
        errdefer l.arena.deinit();
        const a = l.arena.allocator();
        l.front = try .init(a, &.{});
        var none: mono.Product = .{};
        errdefer for (l.front.crates.items) |c| for (c.faults()) |f| std.debug.print("{t} {s}\n", .{ f.code, f.text });
        _ = try compile.add(&l.front, source, &none, .rust2024, &.{});
        l.db = try l.front.queries(lanes);
        var q = l.db.worker(a, 0);
        q.query_scratch = t.allocator;
        defer bodies.stored.release(&q);
        try q.buildIndex();
    }

    fn addMiddle(l: *Library, source: S, budget: *Budget, room: usize) !void {
        var front: session.Session = try .init(l.arena.allocator(), l.front.crates.items);
        front.base = &l.db;
        var none: mono.Product = .{};
        l.beside = try compile.add(&front, source, &none, .rust2024, try l.arena.allocator().dupe(names.Dependency, &.{.{ .name = "entry", .crate = l.front.crates.items[0] }}));
        l.common = try .create(budget, room);
    }

    fn deinit(l: *Library) void {
        if (l.common) |c| c.destroy();
        bodies.stored.dismiss(&l.db);
        l.arena.deinit();
    }

    fn program(l: *Library, a: A, source: S, product: *mono.Product) !void {
        const library = l.front.crates.items[0];
        var crates = [_]*const names.Crate{ library, l.beside orelse library };
        const n: usize = if (l.beside != null) 2 else 1;
        var front: session.Session = try .init(a, crates[0..n]);
        front.base = &l.db;
        if (l.common) |c| {
            front.common = .{ .of = c, .own = .full };
            front.common.?.own.unset(1);
        }
        const text = try std.mem.concat(a, u8, &.{ "#![no_main] use entry::*; ", if (n == 2) "use middle::*; " else "", "struct L(i32); ", source, " #[unsafe(no_mangle)] pub extern \"C\" fn main()->i32{ f() }" });
        return compile.onTop(a, &front, text, null, product, .rust2024, (&[_]names.Dependency{ .{ .name = "entry", .crate = library }, .{ .name = "middle", .crate = crates[1] } })[0..n]);
    }

    fn expect(l: *Library, source: S, expected: i32) !void {
        var arena = std.heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var product: mono.Product = .{ .compare = true };
        errdefer std.debug.print("source {s} fault {?s}\n", .{ source, product.fault });
        try l.program(a, source, &product);
        var code = try @import("../../code/native_test.zig").publish(a, &product.module);
        defer code.deinit();
        const run = try code.getFn(*const fn () callconv(.c) i32, 0);
        try t.expectEqual(expected, run());
    }

    fn made(l: *Library) !usize {
        return count(@ptrCast(@alignCast(l.db.instances.store orelse return 0)));
    }

    fn count(store: *record.Store) usize {
        var n: usize = 0;
        for (store.variants.items) |v| for (&v.shards) |*s| {
            n += s.made.count();
        };
        return n;
    }
};

test "rust.mono an impl of a program changes no instance that the library owns" {
    var l: Library = undefined;
    try l.init(shared, 4);
    defer l.deinit();
    try l.expect("fn f()->i32{each()}", each);
    const before = try l.made();
    try t.expect(before != 0);
    var rows: @import("../programs.zig").Rows = .{};
    const local = "";
    for ([_]struct { S, i32 }{
        .{ "impl Rank for L { fn rank(&self)->i32 {self.0} } fn f()->i32{rank(L(100))+each()}", 100 + each },
        .{ "impl Size for L { fn size(&self)->i32 {self.0} } fn f()->i32{size(L(100))+each()}", 100 + each },
        .{ "impl<'a> Size for &'a L { fn size(&self)->i32 {self.0} } fn f()->i32{size(&L(100))+each()}", 100 + each },
        .{ "impl Size for Own<L> { fn size(&self)->i32 {self.0.0} } fn f()->i32{size(Own(L(100)))+each()}", 100 + each },
        .{ "impl !Plain for L {} fn f()->i32{let l=L(100); l.0+each()}", 100 + each },
        .{ "trait Mine { fn mine(&self)->i32; } impl<T:Size> Mine for T { fn mine(&self)->i32 {self.size()} } fn f()->i32{hidden().mine()+each()}", 2 + each },
        .{ "fn f()->i32{rank(L(1))+plain(L(2))+each()}", 7 + each },
    }) |row| rows.check(l.expect(try std.mem.concat(l.arena.allocator(), u8, &.{ local, row[0] }), row[1]));
    try rows.end();
}

test "rust.mono programs share the instances of the crates that all of them use, and nothing of their own" {
    var budget: Budget = .init(t.allocator, std.math.maxInt(usize));
    // With no room each program makes the records again.
    for ([_]usize{ 1 << 30, 0 }) |room| {
        var l: Library = undefined;
        try l.init(shared, 4);
        defer l.deinit();
        try l.addMiddle(middle, &budget, room);
        const store = &l.common.?.store;
        try l.expect("fn f()->i32{middle()}", whole);
        const before = Library.count(store);
        try t.expectEqual(room != 0, before != 0);
        var rows: @import("../programs.zig").Rows = .{};
        // The number of the program's crate is the same each time, and what it names is not.
        for ([_]struct { S, i32 }{
            .{ "fn f()->i32{middle()}", whole },
            .{ "impl Size for L { fn size(&self)->i32 {self.0} } fn f()->i32{near(L(100))+middle()}", 100 + whole },
            .{ "impl Size for L { fn size(&self)->i32 {self.0+1} } impl Near for L { fn near(&self)->i32 {7} } fn f()->i32{near(L(100))+size(L(1))+middle()}", 9 + whole },
            .{ "impl Rank for Own<L> { fn rank(&self)->i32 {self.0.0} } fn f()->i32{rank(Own(L(60)))+middle()}", 60 + whole },
        }) |row| rows.check(l.expect(row[0], row[1]));
        try t.expectEqual(before, Library.count(store));
        try rows.end();
    }
    try t.expectEqual(0, budget.used());
}

// Reduced from tokio's semaphore: the function of a coroutine has the name of the coroutine's owner, and a record can
// name it to a lane that never met the coroutine. With no room each instance gets such a lane.
test "rust.mono a coroutine's functions are found by the name that a record has" {
    var budget: Budget = .init(t.allocator, std.math.maxInt(usize));
    var l: Library = undefined;
    try l.init(@import("coroutine.zig").prelude ++ "struct Sem; impl Sem { async fn get<T>(&self,x:T)->T {Tick(1).await; x} } async fn free<T>(x:T)->T {x} pub fn wait<T>(x:T)->T {run(free(run(Sem.get(x))))}", 4);
    defer l.deinit();
    try l.addMiddle("#![no_core] use entry::*; pub struct M(pub i32); pub fn middle()->i32 {wait(M(8)).0}", &budget, 0);
    try l.expect("fn f()->i32{middle()}", 8);
}

// Reduced from keccak: a need of a record adds instances, and the map of them may move while it does.
test "rust.mono a record's needs are found when they make the instance map grow" {
    var l: Library = undefined;
    try l.init(shared, 4);
    defer l.deinit();
    var rows: @import("../programs.zig").Rows = .{};
    const a = l.arena.allocator();
    // The numbers of instances here cross two sizes of the map.
    for (0..24) |n| {
        var source: std.ArrayList(u8) = .empty;
        for (0..n) |i| try source.print(a, "fn g{d}()->i32{{0}} ", .{i});
        try source.appendSlice(a, "fn f()->i32{");
        for (0..n) |i| try source.print(a, "g{d}()+", .{i});
        try source.appendSlice(a, "at(1)}");
        rows.check(l.expect(source.items, 31));
    }
    try rows.end();
}

test "rust.mono programs that make one record at the same time agree" {
    var l: Library = undefined;
    try l.init(shared, 8);
    defer l.deinit();
    const Lane = struct {
        l: *Library,
        at: *std.atomic.Value(u32),
        result: anyerror!void = {},

        fn run(x: *@This()) void {
            _ = x.at.fetchSub(1, .acq_rel);
            while (x.at.load(.acquire) != 0) std.atomic.spinLoopHint();
            x.result = x.l.expect("fn f()->i32{each()}", each);
        }
    };
    var at: std.atomic.Value(u32) = .init(4);
    var lanes: [4]Lane = @splat(.{ .l = &l, .at = &at });
    var threads: [4]std.Thread = undefined;
    for (&threads, &lanes) |*thread, *x| thread.* = try .spawn(.{}, Lane.run, .{x});
    for (threads) |thread| thread.join();
    for (lanes) |x| try x.result;
}
