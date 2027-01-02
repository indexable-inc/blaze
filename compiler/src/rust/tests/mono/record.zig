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
const work = @import("../../../fast/work_pool.zig");
const A = std.mem.Allocator;
const S = []const u8;
const heap = std.heap;
const math = std.math;
const mem = std.mem;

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
    \\#![feature(no_core,specialization)] #![no_core] use entry::*; pub struct M(pub i32);
    \\impl Size for M { fn size(&self)->i32 {self.0} } impl Rank for M { fn rank(&self)->i32 {self.0+1} }
    \\pub trait Near { fn near(&self)->i32; } impl<T:Size> Near for T { default fn near(&self)->i32 {self.size()} } impl Near for M { fn near(&self)->i32 {50} }
    \\pub fn near<T:Near>(x:T)->i32 { x.near() }
    \\static HERE:[i32;2]=[40,41];
    \\pub fn middle()->i32 { size(M(10)) + rank(M(20)) + rank(Own(M(1))) + near(M(1)) + near(5u8) + HERE[1] + plain(M(3)) + at(1) }
;
/// What `middle` returns.
const whole = 10 + 21 + 1 + 50 + 3 + 41 + 6 + 31;

const Library = struct {
    arena: heap.ArenaAllocator,
    front: session.Session,
    db: session.Database,
    /// The crates that programs use beside the library, `middle` first, and what they share about them.
    beside: std.ArrayList(*const names.Crate) = .empty,
    common: ?*record.Common = null,
    /// Has every number between those crates and the program's own, which is then the last.
    unused: ?*const names.Crate = null,
    /// A build's, which makes instances on all of its threads and reads graphs as often as it wants.
    pool: ?*work.WorkPool = null,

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
        try l.addBeside(source);
        l.common = try .create(budget, room);
    }

    fn addBeside(l: *Library, source: S) !void {
        const a = l.arena.allocator();
        var front: session.Session = try .init(
            a,
            try mem.concat(a, *const names.Crate, &.{ l.front.crates.items, l.beside.items }),
        );
        front.base = &l.db;
        var none: mono.Product = .{};
        try l.beside.append(
            a,
            try compile.add(
                &front,
                source,
                &none,
                .rust2024,
                try a.dupe(names.Dependency, &.{.{ .name = "entry", .crate = l.front.crates.items[0] }}),
            ),
        );
    }

    fn deinit(l: *Library) void {
        if (l.common) |c| c.destroy();
        bodies.stored.dismiss(&l.db);
        l.arena.deinit();
    }

    fn program(l: *Library, a: A, source: S, product: *mono.Product) !void {
        return l.measured(a, source, product, null);
    }

    fn measured(l: *Library, a: A, source: S, product: *mono.Product, coverage: ?*mono.Coverage) !void {
        const library = l.front.crates.items[0];
        const n = l.beside.items.len;
        var front: session.Session = try .init(
            a,
            try mem.concat(a, *const names.Crate, &.{ &.{library}, l.beside.items }),
        );
        front.base = &l.db;
        if (l.common) |of| {
            front.common = .{ .of = of, .own = .full };
            for (l.beside.items) |c| front.common.?.own.unset(@backingInt(c.options.id));
        }
        if (l.unused) |none| try front.crates.appendNTimes(a, none, session.most_crates - 1 - front.crates.items.len);
        const text = try mem.concat(
            a,
            u8,
            &.{
                "#![feature(coroutines,extern_types,negative_impls,specialization)] #![no_main] use entry::*; ",
                if (n != 0) "use middle::*; " else "",
                "struct L(i32); ",
                source,
                " #[unsafe(no_mangle)] pub extern \"C\" fn main()->i32{ f() }",
            },
        );
        const root = try compile.add(
            &front,
            text,
            product,
            .rust2024,
            (&[_]names.Dependency{
                .{ .name = "entry", .crate = library },
                .{ .name = "middle", .crate = if (n != 0) l.beside.items[0] else library },
            })[0..@min(2, n + 1)],
        );
        var db = try front.queries(1);
        // As in a score: the program frees what it has read.
        const judged = try a.alloc(bool, db.offsets.len);
        @memset(judged, false);
        var waiting: @TypeOf(db.passing.?).Memory = .init(t.allocator);
        defer waiting.deinit();
        if (l.pool == null) {
            db.passing = .{ .until = .{ .readers = .{ .memory = &waiting, .judged = judged, .programs = 1 } } };
        }
        var q = db.worker(a, 0);
        defer bodies.stored.release(&q);
        // A score goes on without the impls that have no place.
        q.buildIndex() catch |err| if (err != error.Reported) return err;
        if (coverage) |c| c.* = .{ .root = root.options.id };
        return mono.fromDatabase(
            a,
            &db,
            root,
            l.pool,
            product,
            if (coverage) |c| .{ .backing = t.allocator, .coverage = c } else null,
        );
    }

    fn expect(l: *Library, source: S, expected: i32) !void {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var product: mono.Product = .{ .compare = true };
        errdefer std.debug.print("source {s} fault {?s}\n", .{ source, product.said.fault });
        try l.program(a, source, &product);
        var code = try @import("../../../codegen/tests/calling.zig").publish(a, &product.module);
        defer code.deinit();
        const run = try code.getFn(*const fn () callconv(.c) i32, 0);
        try t.expectEqual(expected, run());
    }

    fn made(l: *Library) !usize {
        return count(@ptrCast(@alignCast(l.db.instances.store orelse return 0)));
    }

    fn count(store: *record.Store) usize {
        var n: usize = 0;
        for (store.variants.items) |v| {
            for (&v.shards) |*s| {
                n += s.made.count();
            }
        }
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
        .{
            "impl Size for Own<L> { fn size(&self)->i32 {self.0.0} } fn f()->i32{size(Own(L(100)))+each()}",
            100 + each,
        },
        .{ "impl !Plain for L {} fn f()->i32{let l=L(100); l.0+each()}", 100 + each },
        .{
            "trait Mine { fn mine(&self)->i32; } impl<T:Size> Mine for T { fn mine(&self)->i32 {self.size()} } fn f()->i32{hidden().mine()+each()}",
            2 + each,
        },
        .{ "fn f()->i32{rank(L(1))+plain(L(2))+each()}", 7 + each },
    }) |row| rows.check(l.expect(try mem.concat(l.arena.allocator(), u8, &.{ local, row[0] }), row[1]));
    try rows.end();
}

test "rust.mono programs share the instances of the crates that all of them use, and nothing of their own" {
    var budget: Budget = .init(t.allocator, math.maxInt(usize));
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
            .{
                "impl Size for L { fn size(&self)->i32 {self.0+1} } impl Near for L { fn near(&self)->i32 {7} } fn f()->i32{near(L(100))+size(L(1))+middle()}",
                9 + whole,
            },
            .{
                "impl Rank for Own<L> { fn rank(&self)->i32 {self.0.0} } fn f()->i32{rank(Own(L(60)))+middle()}",
                60 + whole,
            },
        }) |row| rows.check(l.expect(row[0], row[1]));
        try t.expectEqual(before, Library.count(store));
        try rows.end();
    }
    try t.expectEqual(0, budget.used());
}

test "rust.mono threads make the instances of a program, and number them as one does" {
    const lease = try work.acquirePool(t.io, 4);
    defer lease.release();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    // More instances of the program than are made one by one, a constant, a closure, an address and one more wave.
    const source =
        \\struct G<T>(T); impl<T:Size> Size for G<T> { fn size(&self)->i32 { self.0.size() + 1 } } impl Rank for L { fn rank(&self)->i32 {self.0} }
        \\const START:i32 = 10; static KEPT:[i32;2]=[1,2]; trait Named { const N:i32; } impl<T> Named for G<T> { const N:i32=START+1; }
        \\fn one<T:Size>(x:T)->i32 { two(G(x)) } fn two<T:Size>(x:T)->i32 { size(x) + <G<T> as Named>::N }
        \\fn a0()->i32{one(1i32)} fn a1()->i32{one(1u8)} fn a2()->i32{one(G(1i32))} fn a3()->i32{one(G(1u8))} fn a4()->i32{rank(L(3))} fn a5()->i32{KEPT[1]}
        \\fn a6()->i32{let g:fn()->i32=a5; g()} fn a7()->i32{one(Own(1i32))} fn a8()->i32{one(G(G(1u8)))} fn a9()->i32{each()}
        \\fn f()->i32{a0()+a1()+a2()+a3()+a4()+a5()+a6()+a7()+a8()+a9()}
    ;
    const value = (2 + 1 + 11) +
        (3 + 1 + 11) +
        (2 + 2 + 11) +
        (3 + 2 + 11) +
        3 +
        2 +
        2 +
        (5 + 1 + 11) +
        (3 + 3 + 11) +
        each;
    var images: [2]S = undefined;
    for (&images, [_]?*work.WorkPool{ null, lease.pool }) |*to, pool| {
        var l: Library = undefined;
        try l.init(shared, 8);
        defer l.deinit();
        l.pool = pool;
        try l.expect(source, value);
        var product: mono.Product = .{};
        try l.program(a, source, &product);
        to.* = (try @import("../../../codegen/x86_64.zig").compileModule(a, &product.module, .native)).bytes.items;
    }
    try t.expectEqualSlices(u8, images[0], images[1]);
}

// Reduced from a score of many crates. An impl for a refused type could be one for any type, so a search in a program
// with such an impl fails, and the record of the failure does not name the crate that has it.
test "rust.mono what fails in one program is made again in the next" {
    var budget: Budget = .init(t.allocator, math.maxInt(usize));
    var l: Library = undefined;
    try l.init(shared, 4);
    defer l.deinit();
    try l.addMiddle(middle, &budget, 1 << 30);
    try l.addBeside(
        "#![feature(no_core,specialization)] #![no_core] use entry::*; struct G<T>(T); type Bad=G; impl Size for Bad { fn size(&self)->i32 {0} }",
    );
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    var product: mono.Product = .{};
    try t.expectError(error.Reported, l.program(arena.allocator(), "fn f()->i32{middle()}", &product));
    _ = l.beside.pop();
    try l.expect("fn f()->i32{middle()}", whole);
}

// A crate can be a dependency of many programs and the root of none, so a dependent has to say what is wrong with it.
test "rust.mono every program on a shared layer reports the borrows that are wrong in a crate that it shares" {
    var budget: Budget = .init(t.allocator, math.maxInt(usize));
    // With room the second program finds the record of the failure, and without it finds the fault again.
    for ([_]usize{ 1 << 30, 0 }) |room| {
        var l: Library = undefined;
        try l.init(shared, 4);
        defer l.deinit();
        try l.addMiddle(
            "#![feature(no_core,specialization)] #![no_core] use entry::*; pub fn long<'a>(x:&i32,y:&'a i32)->&'a i32 {x} fn keep<T:'static>(x:T) {} fn hold<'a>(x:&'a i32,y:&'static i32)->i32 {keep(y); *x} pub fn sound()->i32 {hold(&4,&5)} pub fn middle()->i32 {*long(&3,&4)}",
            &budget,
            room,
        );
        for (0..2) |_| {
            try l.expect("fn f()->i32{sound()}", 4);
            var arena = heap.ArenaAllocator.init(t.allocator);
            defer arena.deinit();
            var product: mono.Product = .{};
            try t.expectError(error.FlowFault, l.program(arena.allocator(), "fn f()->i32{middle()}", &product));
        }
    }
}

test "rust.mono a recorded move fault points at the second use" {
    var budget: Budget = .init(t.allocator, math.maxInt(usize));
    for ([_]usize{ 1 << 30, 0 }) |room| {
        var l: Library = undefined;
        try l.init(shared, 4);
        defer l.deinit();
        try l.addMiddle(
            \\#![feature(no_core,specialization)] #![no_core] use entry::*;
            \\struct Packet(i32);
            \\fn take(p:Packet)->i32 { p.0 }
            \\pub fn middle()->i32 {
            \\    let p=Packet(3);
            \\    take(p);
            \\    take(p)
            \\}
        , &budget, room);
        const crates = [_]*const names.Crate{ l.front.crates.items[0], l.beside.items[0] };
        for (0..2) |_| {
            var arena = heap.ArenaAllocator.init(t.allocator);
            defer arena.deinit();
            var product: mono.Product = .{};
            var coverage: mono.Coverage = undefined;
            try l.measured(arena.allocator(), "fn f()->i32{middle()}", &product, &coverage);
            try t.expectEqual(1, coverage.failures.items.len);
            const failure = coverage.failures.items[0];
            try t.expectEqualStrings("moved", failure.reason);
            try t.expectEqual(l.beside.items[0].options.id, failure.def.owner());
            const location: mono.Coverage.Location = .{ .def = failure.def, .site = failure.flow_site };
            try t.expectEqual(7, (try location.find(&crates)).?.line());
            const fallback: mono.Coverage.Location = .{ .def = failure.def, .site = null };
            try t.expectEqual(4, (try fallback.find(&crates)).?.line());
        }
    }
}

// In the scorer's process a small crate can come after two thousand others that share its numbers.
test "rust.mono the last crate that has a number can use a function that the compiler makes" {
    var l: Library = undefined;
    try l.init(shared, 4);
    defer l.deinit();
    try l.addBeside(middle);
    const none = try names.Crate.empty(l.arena.allocator(), l.front.symbols);
    l.unused = &none;
    try l.expect("static T:[i32;2]=[1,2]; fn last(i:usize)->i32{T[i]} fn f()->i32{last(1)+at(1)}", 33);
}

// Reduced from gix-hash. The lane that makes records for `Common` ends before the program that uses it, and it was the
// first to evaluate the constant in the type, so the program's answer had words in the lane's memory. `t.allocator`
// fills what is freed.
test "rust.mono what a refused constant says outlives the lane that evaluated it" {
    var budget: Budget = .init(t.allocator, math.maxInt(usize));
    var l: Library = undefined;
    try l.init(shared, 4);
    defer l.deinit();
    try l.addMiddle(
        "#![feature(no_core,specialization)] #![no_core] use entry::*; const BAD:usize=1u8; pub fn holds()->i32{ let x:&[u8;BAD]; 1 }",
        &budget,
        1 << 30,
    );
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var found: [2]mono.Coverage = undefined;
    for (&found) |*coverage| {
        var product: mono.Product = .{};
        try l.measured(a, "fn f()->i32{0} fn g()->i32{holds()}", &product, coverage);
    }
    for (found) |coverage| {
        errdefer for (coverage.failures.items) |f| std.debug.print("{t} {s} {?}\n", .{ f.step, f.reason, f.why });
        try t.expectEqual(1, coverage.failures.items.len);
        for (coverage.failures.items) |f| {
            try t.expectEqualStrings(
                "mismatched_types u8",
                l.front.symbols.get((f.why orelse return error.NoCause).reason),
            );
        }
    }
}

// Reduced from tokio's semaphore: the function of a coroutine has the name of the coroutine's owner, and a record can
// name it to a lane that never met the coroutine. With no room each instance gets such a lane.
test "rust.mono a coroutine's functions are found by the name that a record has" {
    var budget: Budget = .init(t.allocator, math.maxInt(usize));
    var l: Library = undefined;
    try l.init(
        @import("coroutine.zig").prelude ++
            "struct Sem; impl Sem { async fn get<T>(&self,x:T)->T {Tick(1).await; x} } async fn free<T>(x:T)->T {x} pub fn wait<T>(x:T)->T {run(free(run(Sem.get(x))))}",
        4,
    );
    defer l.deinit();
    try l.addMiddle(
        "#![feature(no_core,specialization)] #![no_core] use entry::*; pub struct M(pub i32); pub fn middle()->i32 {wait(M(8)).0}",
        &budget,
        0,
    );
    try l.expect("fn f()->i32{middle()}", 8);
}

// Reduced from corosensei, which takes the address of a label by a foreign static. The record used to ask for the
// memory of that static, and it has none.
test "rust.mono a record can name a function by a foreign static" {
    const builtin = @import("builtin");
    const label = (if (builtin.os.tag == .macos) "_" else "") ++ "mark";
    const code = if (builtin.cpu.arch == .aarch64) "\"mov w0, #9\"" else "\"mov eax, 9\"";
    var budget: Budget = .init(t.allocator, math.maxInt(usize));
    var l: Library = undefined;
    try l.init(shared, 4);
    defer l.deinit();
    try l.addMiddle(
        "#![feature(no_core,rustc_attrs)] #![no_core] use entry::*; #[rustc_builtin_macro] macro_rules! global_asm{()=>{}} global_asm!(\".text\", \".globl " ++ label ++ "\", \".p2align 4\", \"" ++ label ++ ":\", " ++ code ++ ", \"ret\"); " ++
            "unsafe extern \"C\" { static mark:u8; #[link_name=\"mark\"] fn call()->i32; } pub fn at_mark()->usize { &raw const mark as usize } pub fn middle()->i32 { (at_mark() & 3) as i32 + unsafe{call()} }",
        &budget,
        1 << 30,
    );
    for (0..2) |_| try l.expect("fn f()->i32{let n=at_mark(); if n==0 {0} else {middle()}}", 9);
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

test "rust.mono unsigned range next lowers from a cached library instance" {
    const library = shared ++
        \\impl Duplicable for u32 {}
        \\impl<T:?Sized> Receiver for &mut T {}
        \\#[lang="Option"] pub enum Option<T>{#[lang="None"] None,#[lang="Some"] Some(T)}
        \\#[lang="Range"] pub struct Range<T>{pub start:T,pub end:T}
        \\#[lang="iterator"] pub trait Iterator{type Item; #[lang="next"] fn next(&mut self)->Option<Self::Item>;}
        \\impl Iterator for Range<u32>{
        \\    type Item=u32;
        \\    fn next(&mut self)->Option<u32>{
        \\        let n=self.start;
        \\        if n<self.end {self.start=n+1;Option::Some(n)} else {Option::None}
        \\    }
        \\}
        \\pub fn first()->i32 {
        \\    let mut r=Range{start:7u32,end:10u32};
        \\    match r.next(){Option::Some(n)=>n as i32, Option::None=>0}
        \\}
    ;
    var l: Library = undefined;
    try l.init(library, 1);
    defer l.deinit();
    const source = "fn f()->i32{first()}";
    try l.expect(source, 7);
    try t.expect(try l.made() != 0);
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    var product: mono.Product = .{};
    try l.program(arena.allocator(), source, &product);
    for (product.module.functions.items) |*f| {
        if (f.ret_type != .pair64 or f.param_count != 1) continue;
        try t.expectEqual(@as(usize, 1), f.blocks.items.len);
        return;
    }
    return error.MissingIterator;
}

test "rust.mono shared library honors program overflow and ub check options" {
    const library =
        \\#![rustc_preserve_ub_checks]
        \\#[lang="sized"] pub trait Sized {}
        \\#[lang="copy"] pub trait Duplicable {}
        \\impl Duplicable for u8 {}
        \\impl Duplicable for bool {}
        \\impl Duplicable for i32 {}
        \\#[lang="drop"] pub trait Dispose {}
        \\#[lang="drop_glue"] fn drop_glue<T:?Sized>(_: &mut T) {}
        \\#[lang="panic_const_add_overflow"] fn add_overflow() -> ! { loop {} }
        \\#[lang="panic_const_shl_overflow"] fn shl_overflow() -> ! { loop {} }
        \\#[rustc_intrinsic] const fn overflow_checks() -> bool;
        \\#[rustc_intrinsic] const fn ub_checks() -> bool;
        \\#[rustc_inherit_overflow_checks]
        \\#[inline(never)]
        \\pub fn add(a: u8, b: u8) -> u8 { a + b }
        \\#[rustc_inherit_overflow_checks]
        \\#[inline(never)]
        \\pub fn lib_overflow() -> bool { ((|| overflow_checks()) as fn() -> bool)() }
        \\#[rustc_inherit_overflow_checks]
        \\#[inline(never)]
        \\pub fn lib_const_closure_overflow() -> bool { (const { (|| overflow_checks()) as fn() -> bool })() }
        \\#[inline(never)]
        \\pub fn plain_overflow() -> bool { overflow_checks() }
        \\#[inline(never)]
        \\pub fn lib_ub() -> bool { ub_checks() }
    ;
    var l: Library = undefined;
    try l.init(library, 4);
    defer l.deinit();
    const cases = [_]struct {
        edition: @import("../../ids.zig").Edition,
        flags: []const S,
        want: i32,
        want_panic_call: bool,
    }{
        .{ .edition = .rust2024, .flags = &.{"overflow_checks"}, .want = 1 | (30 << 4), .want_panic_call = true },
        .{ .edition = .rust2024, .flags = &.{}, .want = 4 << 4, .want_panic_call = false },
        .{ .edition = .rust2024, .flags = &.{"ub_checks"}, .want = 4 | (4 << 4), .want_panic_call = false },
        .{ .edition = .blaze2027, .flags = &.{}, .want = 1 | (30 << 4), .want_panic_call = true },
    };
    const body =
        \\fn f() -> i32 {
        \\    let ov = lib_overflow();
        \\    let cov = lib_const_closure_overflow();
        \\    if ov != cov { return -1; }
        \\    let plain = plain_overflow();
        \\    let ub = lib_ub();
        \\    let sum = if ov { add(10, 20) } else { add(250, 10) };
        \\    (ov as i32) | ((plain as i32) << 1) | ((ub as i32) << 2) | ((sum as i32) << 4)
        \\}
    ;
    for (cases) |c| {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const lib_crate = l.front.crates.items[0];
        var front: session.Session = try .init(a, &.{lib_crate});
        front.base = &l.db;
        var product: mono.Product = .{ .compare = true, .cfg_flags = c.flags };
        const text = try mem.concat(
            a,
            u8,
            &.{ "#![no_main] use entry::*; ", body, " #[unsafe(no_mangle)] pub extern \"C\" fn main()->i32{ f() }" },
        );
        const root = try compile.add(&front, text, &product, c.edition, &.{.{ .name = "entry", .crate = lib_crate }});
        var db = try front.queries(1);
        var q = db.worker(a, 0);
        defer bodies.stored.release(&q);
        try q.buildIndex();
        try mono.fromDatabase(a, &db, root, null, &product, null);
        var has_panic_call = false;
        for (product.module.functions.items) |*f| {
            if (f.param_count != 2) continue;
            for (f.insts.items(.op)) |op| {
                if (op == .call) has_panic_call = true;
            }
        }
        try t.expectEqual(c.want_panic_call, has_panic_call);
        var code = try @import("../../../codegen/tests/calling.zig").publish(a, &product.module);
        defer code.deinit();
        const run = try code.getFn(*const fn () callconv(.c) i32, product.entry);
        try t.expectEqual(c.want, run());
    }
}
