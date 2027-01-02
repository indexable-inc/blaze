//! A build that takes instances from the last one gives the program that a build from nothing gives.
const std = @import("std");
const t = std.testing;
const check = @import("../check.zig");
const mono = @import("../mono/mod.zig");
const reuse = @import("../reuse.zig");
const Kept = @import("../kept.zig").Kept;
const Session = @import("../session.zig").Session;
const Def = @import("../ids.zig").Def;
const work = @import("../../fast/work_pool.zig");
const prelude = @import("programs.zig").items;
const A = std.mem.Allocator;
const S = []const u8;
const heap = std.heap;
const debug = std.debug;
const ArrayList = std.ArrayList;

threadlocal var text: S = "";

fn read(_: A, _: S) !S {
    return text;
}

const Left = struct { checked: []align(16) const u8 = &.{}, instances: []align(16) const u8 = &.{} };
const Built = struct {
    code: S,
    globals: S,
    /// The functions of which an instance was made, each once and in the order of their text.
    made: S,
    taken: usize,
    held: bool,
    left: Left,

    fn of(a: A, pool: *work.WorkPool, source: S, last: Left, verdict: enum { asked, known }) !Built {
        return build(a, pool, source, last, verdict == .known, .instances);
    }

    fn build(
        a: A,
        pool: *work.WorkPool,
        source: S,
        last: Left,
        known: bool,
        mode: enum { instances, program_only, omit_owners },
    ) !Built {
        var arena: heap.ArenaAllocator = .init(t.allocator);
        defer arena.deinit();
        const mem = arena.allocator();
        text = source;
        var s: Session = try .init(mem, &.{});
        const c = try s.add(.{
            .symbols = s.symbols,
            .id = @fromBackingInt(0),
            .name = "small",
            .file = "small.rs",
            .read = read,
            .edition = .rust2024,
        });
        var db = try s.queries(@intCast(pool.threadCount()));
        var past: reuse.Past = .{ .key = @splat(7), .bytes = last.checked };
        const found = try check.program(
            mem,
            t.allocator,
            &db,
            &.{.{ .crate = c, .known = known }},
            .{ .pool = pool },
            if (known) null else &past,
            .graph,
            null,
        );
        for (found.faults) |f| debug.print("{t} {s}\n", .{ f.cause, f.reason });
        try t.expectEqual(0, found.status());
        const kept = try Kept.open(mem, t.allocator, &db, &past, @splat(9), last.instances, .{ .pool = pool });
        defer kept.close();
        const held = kept.proof != null;
        var product: mono.Product = .{
            .roots = &.{.{ .name = "start", .signature = .{ .uniform = .{ .scalar = .i32, .arity = 1 } } }},
            .kept = if (mode == .instances) try kept.keeper() else null,
        };
        errdefer debug.print("fault {?s}\n", .{product.fault});
        try mono.fromDatabase(mem, &db, c, pool, &product, null);
        kept.watch(if (mode == .omit_owners) &.{} else product.owners);
        _ = try kept.finish(mem);
        var names: std.array_hash_map.String(void) = .empty;
        var taken: usize = 0;
        for (kept.used.items) |x| {
            if (x.from == .made) {
                const d = db.types.get(x.key).fn_def.def;
                try names.put(
                    mem,
                    if (c.column(d, .name) == .empty)
                        @tagName(c.column(d, .kind))
                    else
                        c.symbols.get(c.column(d, .name)),
                    {},
                );
            } else {
                taken += 1;
            }
        }
        std.mem.sort(S, names.keys(), {}, struct {
            fn before(_: void, x: S, y: S) bool {
                return std.mem.lessThan(u8, x, y);
            }
        }.before);
        const code = (try @import("../../codegen/x86_64.zig").compileModule(mem, &product.module, .native)).bytes.items;
        var left = last;
        if (past.left) |x| left.checked = try aligned(a, &.{x});
        if (try kept.save(mem)) |parts| left.instances = try aligned(a, parts);
        return .{
            .code = try a.dupe(u8, code),
            .globals = try a.dupe(u8, product.module.globals.items),
            .made = try std.mem.join(a, " ", names.keys()),
            .taken = taken,
            .left = left,
            .held = held,
        };
    }

    fn aligned(a: A, parts: []const S) ![]align(16) const u8 {
        var n: usize = 0;
        for (parts) |p| n += p.len;
        const out = try a.alignedAlloc(u8, .@"16", n);
        n = 0;
        for (parts) |p| {
            @memcpy(out[n..][0..p.len], p);
            n += p.len;
        }
        return out;
    }
};

const program = prelude ++
    \\#[lang="copy"] trait Copy {} #[lang="drop"] trait Drop { fn drop(&mut self); }
    \\#[lang="unsize"] trait Unsize<T: ?Sized> {} #[lang="coerce_unsized"] trait CoerceUnsized<T> {}
    \\impl<'a, T: ?Sized + Unsize<U>, U: ?Sized> CoerceUnsized<&'a U> for &'a T {}
    \\trait Shape { fn area(&self) -> i32; fn twice(&self) -> i32 { self.area() + self.area() } }
    \\struct Square { side: i32 }
    \\struct Wide<T> { of: T }
    \\impl Shape for Square { fn area(&self) -> i32 { self.side } }
    \\impl<T: Shape> Shape for Wide<T> { fn area(&self) -> i32 { self.of.area() + STEP } }
    \\const STEP: i32 = 3;
    \\static TABLE: [i32; 2] = [5, 6];
    \\fn small(s: &Square) -> i32 { s.side }
    \\fn total<T: Shape>(s: T) -> i32 { s.twice() }
    \\fn apart(x: i32) -> i32 { let f = |y: i32| y + 1; f(x) }
    \\fn listed() -> i32 { let [_, b] = TABLE; b }
    \\fn dynamic(s: &dyn Shape) -> i32 { s.area() }
    \\fn start(x: i32) -> i32 { small(&Square { side: x }) + total(Wide { of: Square { side: x } }) + apart(x) + listed() + dynamic(&Square { side: x }) }
    \\
;

test "rust.kept an edit makes the instances that read what it changed, and the program is that of a build from nothing" {
    const lease = try work.acquirePool(t.io, 2);
    defer lease.release();
    var arena: heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const first: Built = try .of(a, lease.pool, program, .{}, .asked);
    try t.expectEqual(0, first.taken);
    try t.expect(first.left.instances.len != 0);
    // Where every verdict is known, no check asked anything before the instances do.
    const silent: Built = try .of(a, lease.pool, program, .{}, .known);
    try t.expectEqualSlices(u8, first.code, silent.code);
    const after: Built = try .of(a, lease.pool, program, silent.left, .known);
    try t.expectEqualSlices(u8, first.code, after.code);
    try t.expectEqualStrings("", after.made);
    // What is replaced, by what, and the functions of which an instance is made again. Whoever finds a method in an
    // impl reads which items it has.
    for ([_][3]S{
        .{ "fn small", "/// Said.\nfn small", "" },
        .{ "{ s.side }", "{ s.side + 1 }", "small" },
        .{ "y + 1", "y + 2", "apart closure" },
        .{ "i32 = 3", "i32 = 4", "area" },
        .{ "[5, 6]", "[5, 7]", "listed" },
        .{ "fn apart", "fn new() {}\nfn apart", "" },
        .{
            "impl Shape for Square { fn area(&self) -> i32 { self.side }",
            "impl Shape for Square { fn area(&self) -> i32 { self.side } fn twice(&self) -> i32 { 1 }",
            "area start total twice",
        },
        .{ "apart(x) +", "apart(x) + apart(2) +", "start" },
    }) |case| {
        errdefer debug.print("{s} -> {s}\n", .{ case[0], case[1] });
        try t.expectEqual(1, std.mem.count(u8, program, case[0]));
        const source = try std.mem.replaceOwned(u8, a, program, case[0], case[1]);
        const whole: Built = try .of(a, lease.pool, source, .{}, .asked);
        const again: Built = try .of(a, lease.pool, source, first.left, .asked);
        if (!std.mem.eql(u8, whole.code, first.code)) try t.expect(!again.held);
        try t.expectEqualSlices(u8, whole.code, again.code);
        try t.expectEqualStrings(case[2], again.made);
        try t.expect(again.taken != 0);
        const back: Built = try .of(a, lease.pool, program, again.left, .asked);
        try t.expectEqualSlices(u8, first.code, back.code);
    }
}

test "rust.kept a program with the places of its calls is made again when a macro puts one of them elsewhere" {
    const lease = try work.acquirePool(t.io, 2);
    defer lease.release();
    const head = prelude ++
        \\#[lang="copy"] trait Copy {} #[lang="drop"] trait Drop { fn drop(&mut self); }
        \\#[lang="panic_location"] struct Location<'a> { filename: &'a str, line: u32, col: u32 }
        \\#[rustc_intrinsic] fn caller_location() -> &'static Location<'static>;
        \\#[track_caller] fn column() -> u32 { caller_location().col }
        \\
    ;
    // Neither edit moves a token of the file: one takes the other argument, one the other of two equal calls.
    for ([_][2]S{
        .{
            \\macro_rules! pick { ($x:expr, $y:expr) => { $x } }
            \\fn start(x: i32) -> i32 { x + pick!(column(), column()) as i32 }
            ,
            \\macro_rules! pick { ($x:expr, $y:expr) => { $y } }
            \\fn start(x: i32) -> i32 { x + pick!(column(), column()) as i32 }
        },
        .{
            \\macro_rules! own { () => { fn own() -> u32 { column() } } }
            \\#[cfg(all())] own!(); #[cfg(any())] own!();
            \\fn start(x: i32) -> i32 { x + own() as i32 }
            ,
            \\macro_rules! own { () => { fn own() -> u32 { column() } } }
            \\#[cfg(any())] own!(); #[cfg(all())] own!();
            \\fn start(x: i32) -> i32 { x + own() as i32 }
        },
    }) |case| {
        errdefer debug.print("{s}\n", .{case[0]});
        var arena: heap.ArenaAllocator = .init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const source = try std.mem.concat(a, u8, &.{ head, case[0] });
        const other = try std.mem.concat(a, u8, &.{ head, case[1] });
        const first: Built = try .of(a, lease.pool, source, .{}, .asked);
        try t.expect((try Built.of(a, lease.pool, source, first.left, .asked)).held);
        const fresh: Built = try .of(a, lease.pool, other, .{}, .asked);
        const edited: Built = try .of(a, lease.pool, other, first.left, .asked);
        try t.expect(!edited.held);
        try t.expect(!std.mem.eql(u8, first.globals, fresh.globals));
        try t.expectEqualSlices(u8, fresh.globals, edited.globals);
        try t.expectEqualSlices(u8, fresh.code, edited.code);
    }
}

test "rust.kept a message quotes the source as it is now, also where only the spaces or a macro changed" {
    const lease = try work.acquirePool(t.io, 2);
    defer lease.release();
    const head = prelude ++
        \\#[lang="copy"] trait Copy {} #[lang="drop"] trait Drop { fn drop(&mut self); }
        \\#[lang="tuple_trait"] trait Tuple {}
        \\#[lang="fn_once"] #[rustc_paren_sugar] trait FnOnce<A: Tuple> {
        \\    #[lang="fn_once_output"] type Output; extern "rust-call" fn call_once(self, a: A) -> Self::Output;
        \\}
        \\#[lang="fn_mut"] #[rustc_paren_sugar] trait FnMut<A: Tuple>: FnOnce<A> {}
        \\#[lang="fn"] #[rustc_paren_sugar] trait Fn<A: Tuple>: FnMut<A> {}
        \\#[rustc_diagnostic_item="blaze_assert"] fn assert<F: FnOnce() -> bool>(code holds: F) { holds(); }
        \\#[rustc_diagnostic_item="blaze_assert_failed"] fn failed(text: &str, l: &i32, r: &i32) -> bool {
        \\    unsafe { said(text) }
        \\}
        \\extern "C" { fn said(text: &str) -> bool; }
        \\
    ;
    for ([_][3]S{
        .{ "fn start(x: i32) -> i32 { assert(x+2 == 9); x }", "x+2", "x + 2" },
        .{
            "fn start(x: i32) -> i32 { assert(x+2 == 9 && { /** said */ fn g() {} true }); x }",
            "x+2",
            "x + 2",
        },
        .{
            "macro_rules! pick { ($x:expr, $y:expr) => { assert($x) } } " ++
                "fn start(x: i32) -> i32 { pick!(x+2 == 9, x + 2 == 9); x }",
            "assert($x)",
            "assert($y)",
        },
    }) |case| {
        errdefer debug.print("{s}\n", .{case[0]});
        var arena: heap.ArenaAllocator = .init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const source = try std.mem.concat(a, u8, &.{ head, case[0] });
        const other = try std.mem.replaceOwned(u8, a, source, case[1], case[2]);
        const first: Built = try .of(a, lease.pool, source, .{}, .asked);
        const whole: Built = try .of(a, lease.pool, other, .{}, .asked);
        try t.expect(!std.mem.eql(u8, first.code, whole.code));
        try t.expectEqualSlices(u8, whole.code, (try Built.of(a, lease.pool, other, first.left, .asked)).code);
    }
}

test "rust.kept an instance that is taken still says what it does for each constant that a call passes" {
    const lease = try work.acquirePool(t.io, 2);
    defer lease.release();
    var arena: heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const source = try std.mem.concat(a, u8, &.{
        try std.mem.replaceOwned(
            u8,
            a,
            program,
            "small(&Square { side: x }) +",
            "small(&Square { side: x }) + near() +",
        ),
        \\enum Way { Here, There }
        \\extern "C" { fn away(); }
        \\fn go(way: Way) { match way { Way::Here => {} Way::There => unsafe { away() } } }
        \\fn through(way: Way) { go(way) }
        \\#[blaze::limit(io)] fn near() -> i32 { through(Way::Here); 1 }
        \\
    });
    const first: Built = try .of(a, lease.pool, source, .{}, .asked);
    const edited = try std.mem.replaceOwned(u8, a, source, "{ s.side }", "{ s.side + 1 }");
    const again: Built = try .of(a, lease.pool, edited, first.left, .asked);
    try t.expectEqual(null, std.mem.find(u8, again.made, "through"));
    try t.expectEqualSlices(u8, (try Built.of(a, lease.pool, edited, .{}, .asked)).code, again.code);
    const far = try std.mem.replaceOwned(u8, a, source, "through(Way::Here)", "through(Way::There)");
    try t.expectError(error.EffectViolation, Built.of(a, lease.pool, far, first.left, .asked));
}

test "rust.mono native program reads reject a reached edit and expose a missing owner" {
    const lease = try work.acquirePool(t.io, 2);
    defer lease.release();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const source = prelude ++
        "#[lang=\"copy\"] trait Copy {} #[lang=\"drop\"] trait Drop { fn drop(&mut self); }" ++
        "fn other(x:i32)->i32{x+3} fn start(x:i32)->i32{x+4}";
    // A private body has no instance row to invalidate the program for us.
    const first: Built = try .build(a, lease.pool, source, .{}, false, .program_only);
    const outside = try std.mem.replaceOwned(u8, a, source, "+3", "+77");
    const same: Built = try .build(a, lease.pool, outside, first.left, false, .program_only);
    try t.expect(same.held);
    try t.expectEqualSlices(u8, first.code, same.code);
    const inside = try std.mem.replaceOwned(u8, a, source, "+4", "+8");
    const changed: Built = try .build(a, lease.pool, inside, first.left, false, .program_only);
    try t.expect(!changed.held);
    const broken: Built = try .build(a, lease.pool, source, .{}, false, .omit_owners);
    const missed: Built = try .build(a, lease.pool, inside, broken.left, false, .program_only);
    try t.expect(missed.held and !std.mem.eql(u8, broken.code, missed.code));
}

test "rust.mono native two programs share a new instance and save its original reads" {
    const lease = try work.acquirePool(t.io, 2);
    defer lease.release();
    const pool = lease.pool;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    text = program;
    var s: Session = try .init(a, &.{});
    const c = try s.add(.{
        .symbols = s.symbols,
        .id = @fromBackingInt(0),
        .name = "small",
        .file = "small.rs",
        .read = read,
        .edition = .rust2024,
    });
    var db = try s.queries(@intCast(pool.threadCount()));
    var past: reuse.Past = .{ .key = @splat(7) };
    const found = try check.program(
        a,
        t.allocator,
        &db,
        &.{.{ .crate = c, .known = false }},
        .{ .pool = pool },
        &past,
        .graph,
        null,
    );
    try t.expectEqual(0, found.status());
    var shared: Kept.Shared = .{};
    var last: Left = .{};
    for (0..2) |i| {
        const k = try Kept.open(a, t.allocator, &db, &past, @splat(9), &.{}, .{ .pool = pool });
        defer k.close();
        shared.join(k, .{ .panic = try c.options.panics(), .target = null, .code = true });
        var product: mono.Product = .{
            .roots = &.{.{ .name = "start", .signature = .{ .uniform = .{ .scalar = .i32, .arity = 1 } } }},
            .kept = try k.keeper(),
        };
        try mono.fromDatabase(a, &db, c, pool, &product, null);
        k.watch(product.owners);
        try t.expect(k.used.items.len > 0);
        for (k.used.items) |x| try t.expectEqual(i == 1, x.from.made.lane < past.lanes.len);
        past.facts = k.reuse.facts;
        past.lanes = try k.finish(a);
        if (i == 1) last.instances = try Built.aligned(a, (try k.save(a)).?);
    }
    const edited = try std.mem.replaceOwned(u8, a, program, "i32 = 3", "i32 = 4");
    const after: Built = try .of(a, pool, edited, last, .asked);
    const fresh: Built = try .of(a, pool, edited, .{}, .asked);
    try t.expectEqualStrings("area", after.made);
    try t.expectEqualSlices(u8, fresh.code, after.code);
}

test "rust.kept publish isolates shared records and read lanes from per-target arenas" {
    const Arena = @import("../../fast/arena.zig");
    const lease = try work.acquirePool(t.io, 2);
    defer lease.release();
    const pool = lease.pool;
    var outer: Arena = .init(t.allocator);
    defer outer.deinit();
    const a = outer.allocator();
    text = program;
    var s: Session = try .init(a, &.{});
    const c = try s.add(.{
        .symbols = s.symbols,
        .id = @fromBackingInt(0),
        .name = "small",
        .file = "small.rs",
        .read = read,
        .edition = .rust2024,
    });
    var db = try s.queries(@intCast(pool.threadCount()));
    var past: reuse.Past = .{ .key = @splat(7) };
    const found = try check.program(
        a,
        t.allocator,
        &db,
        &.{.{ .crate = c, .known = false }},
        .{ .pool = pool },
        &past,
        .graph,
        null,
    );
    try t.expectEqual(0, found.status());
    var shelf_arena: Arena = .init(t.allocator);
    defer shelf_arena.deinit();
    const shelf_a = shelf_arena.allocator();
    var shared: Kept.Shared = .{};
    var lanes: ArrayList(*const @import("../types/reads.zig").Reads) = .empty;
    try lanes.appendSlice(shelf_a, past.lanes);
    past.lanes = lanes.items;
    var last: Left = .{};
    var lanes_after_first: usize = 0;
    for (0..2) |i| {
        var target_arena: Arena = .init(t.allocator);
        defer target_arena.deinit();
        const target_a = target_arena.allocator();
        const k = try Kept.open(target_a, t.allocator, &db, &past, @splat(9), &.{}, .{ .pool = pool });
        defer k.close();
        shared.join(k, .{ .panic = try c.options.panics(), .target = null, .code = true });
        var product: mono.Product = .{
            .roots = &.{.{ .name = "start", .signature = .{ .uniform = .{ .scalar = .i32, .arity = 1 } } }},
            .kept = try k.keeper(),
        };
        try mono.fromDatabase(target_a, &db, c, pool, &product, null);
        k.watch(product.owners);
        try t.expect(k.used.items.len > 0);
        for (k.used.items) |x| try t.expectEqual(i == 1, x.from.made.lane < past.lanes.len);
        _ = try k.finishLocal(target_a);
        try k.publish(&shared, &past, &lanes, shelf_a, null);
        if (i == 0) {
            lanes_after_first = past.lanes.len;
        } else {
            // Target 1 reused every instance from `shared`, so no extra read lanes were cloned.
            try t.expectEqual(lanes_after_first, past.lanes.len);
            last.instances = try Built.aligned(a, (try k.save(target_a)).?);
        }
    }
    // Disk-held records promote into `shared` without growing `past.lanes`, then serve the next target.
    var disk_shared: Kept.Shared = .{};
    var disk_lanes: ArrayList(*const @import("../types/reads.zig").Reads) = .empty;
    var disk_past: reuse.Past = .{ .key = @splat(7), .facts = past.facts };
    for (0..2) |_| {
        var target_arena: Arena = .init(t.allocator);
        defer target_arena.deinit();
        const target_a = target_arena.allocator();
        const k = try Kept.open(target_a, t.allocator, &db, &disk_past, @splat(9), last.instances, .{ .pool = pool });
        defer k.close();
        disk_shared.join(k, .{ .panic = try c.options.panics(), .target = null, .code = true });
        var product: mono.Product = .{
            .roots = &.{.{ .name = "start", .signature = .{ .uniform = .{ .scalar = .i32, .arity = 1 } } }},
            .kept = try k.keeper(),
        };
        try mono.fromDatabase(target_a, &db, c, pool, &product, null);
        k.watch(product.owners);
        _ = try k.finishLocal(target_a);
        try k.publish(&disk_shared, &disk_past, &disk_lanes, shelf_a, null);
        try t.expect(disk_shared.entries.count() > 0);
        try t.expectEqual(0, disk_past.lanes.len);
    }
    // Private crate filter excludes instances owned by the leaf crate from `shared`.
    var private_shared: Kept.Shared = .{};
    var private_lanes: ArrayList(*const @import("../types/reads.zig").Reads) = .empty;
    var private_past: reuse.Past = .{ .key = @splat(7), .facts = past.facts };
    {
        var target_arena: Arena = .init(t.allocator);
        defer target_arena.deinit();
        const target_a = target_arena.allocator();
        const k = try Kept.open(target_a, t.allocator, &db, &private_past, @splat(9), &.{}, .{ .pool = pool });
        defer k.close();
        var product: mono.Product = .{
            .roots = &.{.{ .name = "start", .signature = .{ .uniform = .{ .scalar = .i32, .arity = 1 } } }},
            .kept = try k.keeper(),
        };
        try mono.fromDatabase(target_a, &db, c, pool, &product, null);
        k.watch(product.owners);
        _ = try k.finishLocal(target_a);
        try k.publish(&private_shared, &private_past, &private_lanes, shelf_a, @backingInt(c.options.id));
        try t.expectEqual(0, private_shared.entries.count());
        try t.expectEqual(0, private_past.lanes.len);
    }
    const edited = try std.mem.replaceOwned(u8, a, program, "i32 = 3", "i32 = 4");
    const after: Built = try .of(a, pool, edited, last, .asked);
    const fresh: Built = try .of(a, pool, edited, .{}, .asked);
    try t.expectEqualStrings("area", after.made);
    try t.expectEqualSlices(u8, fresh.code, after.code);
}

test "rust.kept unshared lower layer caches in Kept and invalidates on edits" {
    const lease = try work.acquirePool(t.io, 2);
    defer lease.release();
    const pool = lease.pool;
    var arena: heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    const BaseSrc = struct {
        const src = prelude ++
            \\#[lang="copy"] pub trait Copy {} #[lang="drop"] pub trait Drop { fn drop(&mut self); }
            \\pub fn helper(x: i32) -> i32 { x + 10 }
            \\pub fn twice(x: i32) -> i32 { helper(x) + helper(x) }
        ;

        fn readBase(_: A, _: S) !S {
            return src;
        }
    };
    const Run = struct {
        fn build(
            out_a: A,
            wp: *work.WorkPool,
            app_src: S,
            prev: []align(16) const u8,
        ) !struct { code: S, taken: usize, made: usize, saved: []align(16) const u8 } {
            var mem_arena: heap.ArenaAllocator = .init(t.allocator);
            defer mem_arena.deinit();
            const m = mem_arena.allocator();
            var base_s: Session = try .init(m, &.{});
            const base_c = try base_s.add(.{
                .symbols = base_s.symbols,
                .id = @fromBackingInt(0),
                .name = "base",
                .file = "base.rs",
                .read = BaseSrc.readBase,
                .edition = .rust2024,
            });
            var base_db = try base_s.queries(@intCast(wp.threadCount()));
            var base_q = base_db.worker(m, 0);
            try base_q.buildIndex();

            // Layer 1 app crate defines a lang item, disabling `queue.shared[0]` via `hasLangs`.
            var app_s: Session = try .init(m, base_s.crates.items);
            app_s.base = &base_db;
            text = app_src;
            const app_c = try app_s.add(.{
                .symbols = app_s.symbols,
                .id = @fromBackingInt(1),
                .name = "app",
                .file = "app.rs",
                .read = read,
                .edition = .rust2024,
                .deps = &.{.{ .name = "base", .crate = base_c }},
            });
            var db = try app_s.queries(@intCast(wp.threadCount()));
            var past: reuse.Past = .{ .key = @splat(17) };
            const found = try check.program(
                m,
                t.allocator,
                &db,
                &.{.{ .crate = app_c }},
                .{ .pool = wp },
                &past,
                .graph,
                null,
            );
            try t.expectEqual(0, found.status());
            const kept = try Kept.open(m, t.allocator, &db, &past, @splat(19), prev, .{ .pool = wp });
            defer kept.close();
            var product: mono.Product = .{
                .roots = &.{.{ .name = "start", .signature = .{ .uniform = .{ .scalar = .i32, .arity = 1 } } }},
                .kept = try kept.keeper(),
            };
            try mono.fromDatabase(m, &db, app_c, wp, &product, null);
            kept.watch(product.owners);
            _ = try kept.finish(m);
            var taken: usize = 0;
            var made: usize = 0;
            for (kept.used.items) |x| {
                if (x.from == .held) taken += 1 else made += 1;
            }
            const code = (try @import("../../codegen/x86_64.zig").compileModule(
                m,
                &product.module,
                .native,
            )).bytes.items;
            const next = if (try kept.save(m)) |parts| try Built.aligned(out_a, parts) else prev;
            return .{ .code = try out_a.dupe(u8, code), .taken = taken, .made = made, .saved = next };
        }
    };

    const app_v1 =
        \\#![feature(lang_items)]
        \\#[lang = "blaze_auto_copy"] pub trait ExtraLang {}
        \\fn leaf(x: i32) -> i32 { x + 1 }
        \\fn start(x: i32) -> i32 { base::twice(x) + leaf(x) }
    ;
    const app_v2 =
        \\#![feature(lang_items)]
        \\#[lang = "blaze_auto_copy"] pub trait ExtraLang {}
        \\fn leaf(x: i32) -> i32 { x + 2 }
        \\fn start(x: i32) -> i32 { base::twice(x) + leaf(x) }
    ;

    const cold = try Run.build(a, pool, app_v1, &.{});
    // Both base-layer (`helper`, `twice`) and app-layer (`leaf`, `start`) instances are captured in `Kept`.
    try t.expect(cold.made >= 4);
    try t.expectEqual(0, cold.taken);
    try t.expect(cold.saved.len != 0);

    // 1-line edit to `leaf`: `base::helper`, `base::twice`, and `start` must all be `.held`, only `leaf` re-made.
    const inc = try Run.build(a, pool, app_v2, cold.saved);
    const fresh = try Run.build(a, pool, app_v2, &.{});
    try t.expectEqual(1, inc.made);
    try t.expect(inc.taken >= 3);
    try t.expectEqualSlices(u8, fresh.code, inc.code);
}

test "rust.kept save skips rewriting instances-1 on small edits when prior save had lost instances" {
    const lease = try work.acquirePool(t.io, 2);
    defer lease.release();
    const pool = lease.pool;
    var arena: heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    // Include a function calling `blaze_function_digest` (which marks its reads `.faulty`, creating `lost == 1`),
    // plus enough normal functions so `made <= lost + rows / 8` holds after a 1-line edit.
    const src_v1 = prelude ++
        \\#[lang="copy"] trait Copy {} #[lang="drop"] trait Drop { fn drop(&mut self); }
        \\#[rustc_intrinsic] fn blaze_function_digest<T: ?Sized>() -> &'static str;
        \\fn faulty_fn() -> i32 { let _ = blaze_function_digest::<fn()>(); 1 }
        \\fn f0(x: i32) -> i32 { x + 1 }
        \\fn f1(x: i32) -> i32 { x + 2 }
        \\fn f2(x: i32) -> i32 { x + 3 }
        \\fn f3(x: i32) -> i32 { x + 4 }
        \\fn f4(x: i32) -> i32 { x + 5 }
        \\fn f5(x: i32) -> i32 { x + 6 }
        \\fn f6(x: i32) -> i32 { x + 7 }
        \\fn f7(x: i32) -> i32 { x + 8 }
        \\fn f8(x: i32) -> i32 { x + 9 }
        \\fn f9(x: i32) -> i32 { x + 10 }
        \\fn start(x: i32) -> i32 {
        \\    faulty_fn() + f0(x) + f1(x) + f2(x) + f3(x) + f4(x) + f5(x) + f6(x) + f7(x) + f8(x) + f9(x)
        \\}
    ;
    const src_v2 = try std.mem.replaceOwned(u8, a, src_v1, "x + 1 }", "x + 99 }");

    // Cold build saves with `lost == 1` (`faulty_fn`).
    const first: Built = try .of(a, pool, src_v1, .{}, .asked);
    try t.expect(first.left.instances.len != 0);

    // 1-line edit to `f0`: `made == 2` (`faulty_fn` + `f0`), `lost == 1`, `rows == 11`, `2 <= 1 + 11 / 8 = 2`.
    // Because `k.lost != 0`, `Kept.save` returns null instead of rewriting `instances-1`.
    var mem_arena: heap.ArenaAllocator = .init(t.allocator);
    defer mem_arena.deinit();
    const m = mem_arena.allocator();
    text = src_v2;
    var s: Session = try .init(m, &.{});
    const c = try s.add(.{
        .symbols = s.symbols,
        .id = @fromBackingInt(0),
        .name = "small",
        .file = "small.rs",
        .read = read,
        .edition = .rust2024,
    });
    var db = try s.queries(@intCast(pool.threadCount()));
    var past: reuse.Past = .{ .key = @splat(7), .bytes = first.left.checked };
    const found = try check.program(m, t.allocator, &db, &.{.{ .crate = c }}, .{ .pool = pool }, &past, .graph, null);
    try t.expectEqual(0, found.status());
    const kept = try Kept.open(m, t.allocator, &db, &past, @splat(9), first.left.instances, .{ .pool = pool });
    defer kept.close();
    try t.expectEqual(@as(u32, 1), kept.lost);
    var product: mono.Product = .{
        .roots = &.{.{ .name = "start", .signature = .{ .uniform = .{ .scalar = .i32, .arity = 1 } } }},
        .kept = try kept.keeper(),
    };
    try mono.fromDatabase(m, &db, c, pool, &product, null);
    kept.watch(product.owners);
    _ = try kept.finish(m);
    try t.expectEqual(@as(?[]const S, null), try kept.save(m));
    const fresh: Built = try .of(a, pool, src_v2, .{}, .asked);
    const code = (try @import("../../codegen/x86_64.zig").compileModule(m, &product.module, .native)).bytes.items;
    try t.expectEqualSlices(u8, fresh.code, code);
}

test "rust.kept saveShared excludes target-crate generic arguments and seeds another target cleanly" {
    const lease = try work.acquirePool(t.io, 2);
    defer lease.release();
    const pool = lease.pool;
    var arena: heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    const lib_src = prelude ++
        \\#[lang="copy"] pub trait Copy {} #[lang="drop"] pub trait Drop { fn drop(&mut self); }
        \\pub fn add_one(x: i32) -> i32 { x + 1 }
        \\pub fn id<T>(v: T) -> T { v }
    ;
    const bin_a_src =
        \\struct PrivateA(i32);
        \\pub fn start(x: i32) -> i32 { let p = lib::id(PrivateA(x)); lib::add_one(p.0) }
    ;
    const bin_b_src =
        \\pub fn start(x: i32) -> i32 { lib::add_one(x) + 10 }
    ;
    const Reader = struct {
        threadlocal var bin: S = "";

        fn readFile(_: A, file: S) !S {
            return if (std.mem.eql(u8, file, "lib.rs")) lib_src else bin;
        }
    };

    const shared_key: reuse.Key = @splat(21);
    var shared_bytes: []align(16) const u8 = &.{};

    // Build target A and save shared library instances (crate < 1).
    {
        var m_arena: heap.ArenaAllocator = .init(t.allocator);
        defer m_arena.deinit();
        const m = m_arena.allocator();
        Reader.bin = bin_a_src;
        var s: Session = try .init(m, &.{});
        const lib_c = try s.add(.{
            .symbols = s.symbols,
            .id = @fromBackingInt(0),
            .name = "lib",
            .file = "lib.rs",
            .read = Reader.readFile,
            .edition = .rust2024,
        });
        const bin_c = try s.add(.{
            .symbols = s.symbols,
            .id = @fromBackingInt(1),
            .name = "bin_a",
            .file = "bin_a.rs",
            .read = Reader.readFile,
            .edition = .rust2024,
            .deps = &.{.{ .name = "lib", .crate = lib_c }},
        });
        var db = try s.queries(@intCast(pool.threadCount()));
        var past: reuse.Past = .{ .key = @splat(7) };
        const found = try check.program(
            m,
            t.allocator,
            &db,
            &.{ .{ .crate = lib_c }, .{ .crate = bin_c } },
            .{ .pool = pool },
            &past,
            .graph,
            null,
        );
        try t.expectEqual(0, found.status());
        const kept = try Kept.openWithSeed(m, t.allocator, &db, &past, @splat(9), &.{}, null, .{ .pool = pool });
        defer kept.close();
        var product: mono.Product = .{
            .roots = &.{.{ .name = "start", .signature = .{ .uniform = .{ .scalar = .i32, .arity = 1 } } }},
            .kept = try kept.keeper(),
        };
        try mono.fromDatabase(m, &db, bin_c, pool, &product, null);
        _ = try kept.finishLocal(m);
        const parts = (try kept.saveShared(m, shared_key, 1, null)).?;
        shared_bytes = try Built.aligned(a, parts);
        // Probe confirms stored unit count is 1 (`lib::add_one`, excluding `lib::id::<PrivateA>` and `start`),
        // and rejects truncated or structurally invalid files.
        try t.expectEqual(@as(?usize, 1), Kept.probeSharedUnits(&db, &kept.reuse.facts, shared_key, 1, shared_bytes));
        try t.expectEqual(
            @as(?usize, null),
            Kept.probeSharedUnits(&db, &kept.reuse.facts, shared_key, 1, shared_bytes[0 .. shared_bytes.len - 1]),
        );
    }

    // Build target B seeding from `shared_bytes`: reuses `lib::add_one` with 0 library instances made.
    {
        var m_arena: heap.ArenaAllocator = .init(t.allocator);
        defer m_arena.deinit();
        const m = m_arena.allocator();
        Reader.bin = bin_b_src;
        var s: Session = try .init(m, &.{});
        const lib_c = try s.add(.{
            .symbols = s.symbols,
            .id = @fromBackingInt(0),
            .name = "lib",
            .file = "lib.rs",
            .read = Reader.readFile,
            .edition = .rust2024,
        });
        const bin_c = try s.add(.{
            .symbols = s.symbols,
            .id = @fromBackingInt(1),
            .name = "bin_b",
            .file = "bin_b.rs",
            .read = Reader.readFile,
            .edition = .rust2024,
            .deps = &.{.{ .name = "lib", .crate = lib_c }},
        });
        var db = try s.queries(@intCast(pool.threadCount()));
        var past: reuse.Past = .{ .key = @splat(8) };
        const found = try check.program(
            m,
            t.allocator,
            &db,
            &.{ .{ .crate = lib_c }, .{ .crate = bin_c } },
            .{ .pool = pool },
            &past,
            .graph,
            null,
        );
        try t.expectEqual(0, found.status());
        const kept = try Kept.openWithSeed(
            m,
            t.allocator,
            &db,
            &past,
            @splat(10),
            &.{},
            .{ .key = shared_key, .bytes = shared_bytes, .limit = 1 },
            .{ .pool = pool },
        );
        defer kept.close();
        try t.expect(kept.reuse.from_seed);
        try t.expectEqual(@as(?reuse.Key, null), kept.proof);
        var product: mono.Product = .{
            .roots = &.{.{ .name = "start", .signature = .{ .uniform = .{ .scalar = .i32, .arity = 1 } } }},
            .kept = try kept.keeper(),
        };
        try mono.fromDatabase(m, &db, bin_c, pool, &product, null);
        _ = try kept.finishLocal(m);
        var lib_held: usize = 0;
        var lib_made: usize = 0;
        for (kept.used.items) |x| {
            const d = db.types.get(x.key).fn_def.def;
            if (d.crate == 0) {
                if (x.from == .held) lib_held += 1 else lib_made += 1;
            }
        }
        try t.expectEqual(@as(usize, 1), lib_held);
        try t.expectEqual(@as(usize, 0), lib_made);
        // No new shared instances -> saveShared skips rewriting; target save still writes bin_b's own file.
        try t.expectEqual(@as(?[]const S, null), try kept.saveShared(m, shared_key, 1, kept.rows.count()));
        try t.expect((try kept.save(m)) != null);
    }
}

test "rust.kept donor sharing lets a target with no disk cache reuse another target's held instances and invalidate soundly" {
    const Arena = @import("../../fast/arena.zig");
    const lease = try work.acquirePool(t.io, 2);
    defer lease.release();
    const pool = lease.pool;
    var outer: Arena = .init(t.allocator);
    defer outer.deinit();
    const a = outer.allocator();

    const lib_v1 = prelude ++
        \\#[lang="copy"] pub trait Copy {} #[lang="drop"] pub trait Drop { fn drop(&mut self); }
        \\pub fn lib_one(x: i32) -> i32 { x + 1 }
        \\pub fn lib_two(x: i32) -> i32 { x + 2 }
    ;
    const lib_v2 = prelude ++
        \\#[lang="copy"] pub trait Copy {} #[lang="drop"] pub trait Drop { fn drop(&mut self); }
        \\pub fn lib_one(x: i32) -> i32 { x + 1 }
        \\pub fn lib_two(x: i32) -> i32 { x + 200 }
    ;
    const bin1_src = "pub fn start(x: i32) -> i32 { lib::lib_one(x) + lib::lib_two(x) }";
    const bin2_src =
        "fn own_b2(x: i32) -> i32 { x + 10 } pub fn start(x: i32) -> i32 { lib::lib_one(x) + lib::lib_two(x) + own_b2(x) }";

    const Reader = struct {
        threadlocal var lib: S = "";

        fn readFile(_: A, file: S) !S {
            if (std.mem.eql(u8, file, "lib.rs")) return lib;
            if (std.mem.eql(u8, file, "bin1.rs")) return bin1_src;
            return bin2_src;
        }
    };

    // 1. Cold build of bin1 to obtain bin1's own `instances-1` file on disk.
    var bin1_bytes: []align(16) const u8 = &.{};
    {
        var m_arena: Arena = .init(t.allocator);
        defer m_arena.deinit();
        const m = m_arena.allocator();
        Reader.lib = lib_v1;
        var s: Session = try .init(m, &.{});
        const lib_c = try s.add(.{
            .symbols = s.symbols,
            .id = @fromBackingInt(0),
            .name = "lib",
            .file = "lib.rs",
            .read = Reader.readFile,
            .edition = .rust2024,
        });
        const b1_c = try s.add(.{
            .symbols = s.symbols,
            .id = @fromBackingInt(1),
            .name = "bin1",
            .file = "bin1.rs",
            .read = Reader.readFile,
            .edition = .rust2024,
            .deps = &.{.{ .name = "lib", .crate = lib_c }},
        });
        const b2_c = try s.add(.{
            .symbols = s.symbols,
            .id = @fromBackingInt(2),
            .name = "bin2",
            .file = "bin2.rs",
            .read = Reader.readFile,
            .edition = .rust2024,
            .deps = &.{.{ .name = "lib", .crate = lib_c }},
        });
        var db = try s.queries(@intCast(pool.threadCount()));
        var past: reuse.Past = .{ .key = @splat(31) };
        const found = try check.program(
            m,
            t.allocator,
            &db,
            &.{ .{ .crate = lib_c }, .{ .crate = b1_c }, .{ .crate = b2_c } },
            .{ .pool = pool },
            &past,
            .graph,
            null,
        );
        try t.expectEqual(0, found.status());
        const k1 = try Kept.open(m, t.allocator, &db, &past, @splat(41), &.{}, .{ .pool = pool });
        defer k1.close();
        var prod1: mono.Product = .{
            .roots = &.{.{ .name = "start", .signature = .{ .uniform = .{ .scalar = .i32, .arity = 1 } } }},
            .kept = try k1.keeper(),
        };
        try mono.fromDatabase(m, &db, b1_c, pool, &prod1, null);
        _ = try k1.finishLocal(m);
        bin1_bytes = try Built.aligned(a, (try k1.save(m)).?);
    }

    // 2. Multi-bin Shelf run: Target 1 loads `bin1_bytes` (`.held`) and publishes to `shared` as `.donor`.
    //    Target 2 opens with NO disk cache (`&.{}` and no seed) and reuses 100% of library instances via `.donor`,
    //    then saves its own complete `instances-1` file `bin2_bytes`.
    var bin2_bytes: []align(16) const u8 = &.{};
    var bin2_code_v1: S = &.{};
    {
        var shelf_arena: Arena = .init(t.allocator);
        defer shelf_arena.deinit();
        const shelf_a = shelf_arena.allocator();
        Reader.lib = lib_v1;
        var s: Session = try .init(shelf_a, &.{});
        const lib_c = try s.add(.{
            .symbols = s.symbols,
            .id = @fromBackingInt(0),
            .name = "lib",
            .file = "lib.rs",
            .read = Reader.readFile,
            .edition = .rust2024,
        });
        const b1_c = try s.add(.{
            .symbols = s.symbols,
            .id = @fromBackingInt(1),
            .name = "bin1",
            .file = "bin1.rs",
            .read = Reader.readFile,
            .edition = .rust2024,
            .deps = &.{.{ .name = "lib", .crate = lib_c }},
        });
        const b2_c = try s.add(.{
            .symbols = s.symbols,
            .id = @fromBackingInt(2),
            .name = "bin2",
            .file = "bin2.rs",
            .read = Reader.readFile,
            .edition = .rust2024,
            .deps = &.{.{ .name = "lib", .crate = lib_c }},
        });
        var db = try s.queries(@intCast(pool.threadCount()));
        var past: reuse.Past = .{ .key = @splat(31) };
        const found = try check.program(
            shelf_a,
            t.allocator,
            &db,
            &.{ .{ .crate = lib_c }, .{ .crate = b1_c }, .{ .crate = b2_c } },
            .{ .pool = pool },
            &past,
            .graph,
            null,
        );
        try t.expectEqual(0, found.status());
        var shared: Kept.Shared = .{};
        var lanes: ArrayList(*const @import("../types/reads.zig").Reads) = .empty;
        try lanes.appendSlice(shelf_a, past.lanes);
        past.lanes = lanes.items;

        // Target 1: loads bin1_bytes from disk (`.held`), publishes `.donor` to `shared`.
        {
            var t1_arena: Arena = .init(t.allocator);
            defer t1_arena.deinit();
            const t1_a = t1_arena.allocator();
            const k1 = try Kept.open(t1_a, t.allocator, &db, &past, @splat(41), bin1_bytes, .{ .pool = pool });
            defer k1.close();
            shared.join(k1, .{ .panic = try b1_c.options.panics(), .target = null, .code = true });
            var prod1: mono.Product = .{
                .roots = &.{.{ .name = "start", .signature = .{ .uniform = .{ .scalar = .i32, .arity = 1 } } }},
                .kept = try k1.keeper(),
            };
            try mono.fromDatabase(t1_a, &db, b1_c, pool, &prod1, null);
            var lib_held: usize = 0;
            for (k1.used.items) |x| {
                if (db.types.get(x.key).fn_def.def.crate == 0) {
                    try t.expect(x.from == .held);
                    lib_held += 1;
                }
            }
            try t.expectEqual(@as(usize, 2), lib_held);
            _ = try k1.finishLocal(t1_a);
            try k1.publish(&shared, &past, &lanes, shelf_a, @backingInt(b1_c.options.id));
            try t.expectEqual(@as(usize, 1), shared.donors.items.len);
            try t.expectEqual(@as(usize, 2), shared.entries.count());
        }

        // Target 2: NO disk cache (`&.{}`), reuses 100% of lib instances via `.donor`, saves `bin2_bytes`.
        {
            var t2_arena: Arena = .init(t.allocator);
            defer t2_arena.deinit();
            const t2_a = t2_arena.allocator();
            const k2 = try Kept.open(t2_a, t.allocator, &db, &past, @splat(42), &.{}, .{ .pool = pool });
            defer k2.close();
            shared.join(k2, .{ .panic = try b2_c.options.panics(), .target = null, .code = true });
            var prod2: mono.Product = .{
                .roots = &.{.{ .name = "start", .signature = .{ .uniform = .{ .scalar = .i32, .arity = 1 } } }},
                .kept = try k2.keeper(),
            };
            try mono.fromDatabase(t2_a, &db, b2_c, pool, &prod2, null);
            var lib_donor: usize = 0;
            var lib_made: usize = 0;
            for (k2.used.items) |x| {
                if (db.types.get(x.key).fn_def.def.crate == 0) {
                    if (x.from == .donor) lib_donor += 1 else lib_made += 1;
                }
            }
            try t.expectEqual(@as(usize, 2), lib_donor);
            try t.expectEqual(@as(usize, 0), lib_made);
            _ = try k2.finishLocal(t2_a);
            bin2_bytes = try Built.aligned(a, (try k2.save(t2_a)).?);
            const code = (try @import("../../codegen/x86_64.zig").compileModule(
                t2_a,
                &prod2.module,
                .native,
            )).bytes.items;
            bin2_code_v1 = try a.dupe(u8, code);
        }
    }

    // 3. Reload `bin2_bytes` on unchanged lib_v1 (0 made, bit-identical code) and on edited lib_v2
    //    (only `lib_two` invalidated, `lib_one` + `own_b2` + `start` held, bit-identical to fresh lib_v2).
    const Reload = struct {
        fn run(
            out_a: A,
            wp: *work.WorkPool,
            lib_src: S,
            prev: []align(16) const u8,
        ) !struct { code: S, lib_held: usize, lib_made: usize } {
            var m_arena: Arena = .init(t.allocator);
            defer m_arena.deinit();
            const m = m_arena.allocator();
            Reader.lib = lib_src;
            var s: Session = try .init(m, &.{});
            const lib_c = try s.add(.{
                .symbols = s.symbols,
                .id = @fromBackingInt(0),
                .name = "lib",
                .file = "lib.rs",
                .read = Reader.readFile,
                .edition = .rust2024,
            });
            const b1_c = try s.add(.{
                .symbols = s.symbols,
                .id = @fromBackingInt(1),
                .name = "bin1",
                .file = "bin1.rs",
                .read = Reader.readFile,
                .edition = .rust2024,
                .deps = &.{.{ .name = "lib", .crate = lib_c }},
            });
            const b2_c = try s.add(.{
                .symbols = s.symbols,
                .id = @fromBackingInt(2),
                .name = "bin2",
                .file = "bin2.rs",
                .read = Reader.readFile,
                .edition = .rust2024,
                .deps = &.{.{ .name = "lib", .crate = lib_c }},
            });
            var db = try s.queries(@intCast(wp.threadCount()));
            var past: reuse.Past = .{ .key = @splat(31) };
            const found = try check.program(
                m,
                t.allocator,
                &db,
                &.{ .{ .crate = lib_c }, .{ .crate = b1_c }, .{ .crate = b2_c } },
                .{ .pool = wp },
                &past,
                .graph,
                null,
            );
            try t.expectEqual(0, found.status());
            const k2 = try Kept.open(m, t.allocator, &db, &past, @splat(42), prev, .{ .pool = wp });
            defer k2.close();
            var prod2: mono.Product = .{
                .roots = &.{.{ .name = "start", .signature = .{ .uniform = .{ .scalar = .i32, .arity = 1 } } }},
                .kept = try k2.keeper(),
            };
            try mono.fromDatabase(m, &db, b2_c, wp, &prod2, null);
            var lib_held: usize = 0;
            var lib_made: usize = 0;
            for (k2.used.items) |x| {
                if (db.types.get(x.key).fn_def.def.crate == 0) {
                    if (x.from == .held) lib_held += 1 else lib_made += 1;
                }
            }
            const code = (try @import("../../codegen/x86_64.zig").compileModule(
                m,
                &prod2.module,
                .native,
            )).bytes.items;
            return .{ .code = try out_a.dupe(u8, code), .lib_held = lib_held, .lib_made = lib_made };
        }
    };

    const reload_v1 = try Reload.run(a, pool, lib_v1, bin2_bytes);
    try t.expectEqual(@as(usize, 2), reload_v1.lib_held);
    try t.expectEqual(@as(usize, 0), reload_v1.lib_made);
    try t.expectEqualSlices(u8, bin2_code_v1, reload_v1.code);

    const reload_v2 = try Reload.run(a, pool, lib_v2, bin2_bytes);
    const fresh_v2 = try Reload.run(a, pool, lib_v2, &.{});
    try t.expectEqual(@as(usize, 1), reload_v2.lib_held);
    try t.expectEqual(@as(usize, 1), reload_v2.lib_made);
    try t.expectEqualSlices(u8, fresh_v2.code, reload_v2.code);
}

test "rust.kept saveShared unions disjoint library subsets instead of clobbering prior target rows" {
    const lease = try work.acquirePool(t.io, 2);
    defer lease.release();
    const pool = lease.pool;
    var arena: heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    const lib_src = prelude ++
        \\#[lang="copy"] pub trait Copy {} #[lang="drop"] pub trait Drop { fn drop(&mut self); }
        \\pub fn lib_common(x: i32) -> i32 { x + 1 }
        \\pub fn lib_a_only(x: i32) -> i32 { x + 2 }
        \\pub fn lib_b1(x: i32) -> i32 { x + 3 }
        \\pub fn lib_b2(x: i32) -> i32 { x + 4 }
        \\pub fn lib_b3(x: i32) -> i32 { x + 5 }
    ;
    const bin_a_src = "pub fn start(x: i32) -> i32 { lib::lib_common(x) + lib::lib_a_only(x) }";
    const bin_b_src =
        "pub fn start(x: i32) -> i32 { lib::lib_common(x) + lib::lib_b1(x) + lib::lib_b2(x) + lib::lib_b3(x) }";
    const Reader = struct {
        threadlocal var bin: S = "";

        fn readFile(_: A, file: S) !S {
            return if (std.mem.eql(u8, file, "lib.rs")) lib_src else bin;
        }
    };
    const shared_key: reuse.Key = @splat(51);

    const Run = struct {
        fn run(
            out_a: A,
            wp: *work.WorkPool,
            bin_name: S,
            bin_src: S,
            seed_bytes: []align(16) const u8,
            key_salt: u8,
        ) !struct { lib_held: usize, lib_made: usize, updated_seed: ?[]align(16) const u8, units: ?usize } {
            var m_arena: heap.ArenaAllocator = .init(t.allocator);
            defer m_arena.deinit();
            const m = m_arena.allocator();
            Reader.bin = bin_src;
            var s: Session = try .init(m, &.{});
            const lib_c = try s.add(.{
                .symbols = s.symbols,
                .id = @fromBackingInt(0),
                .name = "lib",
                .file = "lib.rs",
                .read = Reader.readFile,
                .edition = .rust2024,
            });
            const bin_c = try s.add(.{
                .symbols = s.symbols,
                .id = @fromBackingInt(1),
                .name = bin_name,
                .file = "bin.rs",
                .read = Reader.readFile,
                .edition = .rust2024,
                .deps = &.{.{ .name = "lib", .crate = lib_c }},
            });
            var db = try s.queries(@intCast(wp.threadCount()));
            var past: reuse.Past = .{ .key = @splat(key_salt) };
            const found = try check.program(
                m,
                t.allocator,
                &db,
                &.{ .{ .crate = lib_c }, .{ .crate = bin_c } },
                .{ .pool = wp },
                &past,
                .graph,
                null,
            );
            try t.expectEqual(0, found.status());
            const seed: ?Kept.Seed = if (seed_bytes.len != 0)
                .{ .key = shared_key, .bytes = seed_bytes, .limit = 1 }
            else
                null;
            const kept = try Kept.openWithSeed(m, t.allocator, &db, &past, @splat(key_salt + 1), &.{}, seed, .{
                .pool = wp,
            });
            defer kept.close();
            var product: mono.Product = .{
                .roots = &.{.{ .name = "start", .signature = .{ .uniform = .{ .scalar = .i32, .arity = 1 } } }},
                .kept = try kept.keeper(),
            };
            try mono.fromDatabase(m, &db, bin_c, wp, &product, null);
            _ = try kept.finishLocal(m);
            var lib_held: usize = 0;
            var lib_made: usize = 0;
            for (kept.used.items) |x| {
                if (db.types.get(x.key).fn_def.def.crate == 0) {
                    if (x.from == .held) lib_held += 1 else lib_made += 1;
                }
            }
            const existing: ?usize = if (kept.reuse.from_seed) kept.rows.count() else null;
            const saved = try kept.saveSharedWith(m, shared_key, 1, existing, 0, 0, false, false);
            const updated = if (saved) |x| try Built.aligned(out_a, x.parts) else null;
            return .{
                .lib_held = lib_held,
                .lib_made = lib_made,
                .updated_seed = updated,
                .units = if (saved) |x| x.units else null,
            };
        }
    };

    // 1. bin_a writes lib-* with {lib_common, lib_a_only} (2 units).
    const r_a = try Run.run(a, pool, "bin_a", bin_a_src, &.{}, 61);
    try t.expectEqual(@as(usize, 0), r_a.lib_held);
    try t.expectEqual(@as(usize, 2), r_a.lib_made);
    try t.expectEqual(@as(?usize, 2), r_a.units);

    // 2. bin_b uses {lib_common, lib_b1, lib_b2, lib_b3} (4 units > 2) and updates lib-*.
    //    Union must contain all 5 units: {lib_common, lib_a_only, lib_b1, lib_b2, lib_b3}.
    const r_b = try Run.run(a, pool, "bin_b", bin_b_src, r_a.updated_seed.?, 63);
    try t.expectEqual(@as(usize, 1), r_b.lib_held);
    try t.expectEqual(@as(usize, 3), r_b.lib_made);
    try t.expectEqual(@as(?usize, 5), r_b.units);

    // 3. Fresh run of bin_a (no own disk cache) seeds from updated lib-* and hits BOTH lib_common and lib_a_only!
    const r_a2 = try Run.run(a, pool, "bin_a", bin_a_src, r_b.updated_seed.?, 65);
    try t.expectEqual(@as(usize, 2), r_a2.lib_held);
    try t.expectEqual(@as(usize, 0), r_a2.lib_made);
    try t.expectEqual(@as(?[]align(16) const u8, null), r_a2.updated_seed);
}

test "rust.kept saved graph clears unreachable faulty vertices so zero-edit reload hits all_held fast path" {
    const lease = try work.acquirePool(t.io, 2);
    defer lease.release();
    const pool = lease.pool;
    var arena: heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    const src_v1 = prelude ++
        \\#[lang="copy"] trait Copy {} #[lang="drop"] trait Drop { fn drop(&mut self); }
        \\#[rustc_intrinsic] fn blaze_function_digest<T: ?Sized>() -> &'static str;
        \\fn faulty_fn() -> i32 { let _ = blaze_function_digest::<fn()>(); 1 }
        \\fn f0(x: i32) -> i32 { x + 1 }
        \\fn f1(x: i32) -> i32 { x + 2 }
        \\fn start(x: i32) -> i32 { faulty_fn() + f0(x) + f1(x) }
    ;
    const src_v2 = try std.mem.replaceOwned(u8, a, src_v1, "x + 1 }", "x + 99 }");

    // Cold save has `lost == 1` (`faulty_fn`), leaving orphaned faulty nodes/edges unless neutralized.
    const first: Built = try .of(a, pool, src_v1, .{}, .asked);
    try t.expect(first.left.instances.len != 0);

    // Zero-edit reload must take the `all_held` fast path (zero faulty readers left in saved graph).
    {
        var m_arena: heap.ArenaAllocator = .init(t.allocator);
        defer m_arena.deinit();
        const m = m_arena.allocator();
        text = src_v1;
        var s: Session = try .init(m, &.{});
        const c = try s.add(.{
            .symbols = s.symbols,
            .id = @fromBackingInt(0),
            .name = "small",
            .file = "small.rs",
            .read = read,
            .edition = .rust2024,
        });
        var db = try s.queries(@intCast(pool.threadCount()));
        var past: reuse.Past = .{ .key = @splat(7), .bytes = first.left.checked };
        const found = try check.program(
            m,
            t.allocator,
            &db,
            &.{.{ .crate = c }},
            .{ .pool = pool },
            &past,
            .graph,
            null,
        );
        try t.expectEqual(0, found.status());
        const kept = try Kept.open(m, t.allocator, &db, &past, @splat(9), first.left.instances, .{ .pool = pool });
        defer kept.close();
        try t.expectEqual(@as(u32, 1), kept.lost);
        try t.expect(kept.reuse.all_held);
        var product: mono.Product = .{
            .roots = &.{.{ .name = "start", .signature = .{ .uniform = .{ .scalar = .i32, .arity = 1 } } }},
            .kept = try kept.keeper(),
        };
        try mono.fromDatabase(m, &db, c, pool, &product, null);
        var held: usize = 0;
        var made: usize = 0;
        for (kept.used.items) |x| {
            if (x.from == .held) held += 1 else made += 1;
        }
        try t.expectEqual(@as(usize, 1), made);
        try t.expect(held >= 3);
        const code = (try @import("../../codegen/x86_64.zig").compileModule(m, &product.module, .native)).bytes.items;
        try t.expectEqualSlices(u8, first.code, code);
    }

    // 1-line edit to `f0` must leave `all_held == false` and still match a fresh build bit-for-bit.
    const edited_inc: Built = try .of(a, pool, src_v2, first.left, .asked);
    const edited_fresh: Built = try .of(a, pool, src_v2, .{}, .asked);
    try t.expectEqualStrings("f0 faulty_fn", edited_inc.made);
    try t.expectEqualSlices(u8, edited_fresh.code, edited_inc.code);
}

test "rust.kept publish clones compact donor subset for minority held promotions and invalidates soundly" {
    const Arena = @import("../../fast/arena.zig");
    const lease = try work.acquirePool(t.io, 2);
    defer lease.release();
    const pool = lease.pool;
    var outer: Arena = .init(t.allocator);
    defer outer.deinit();
    const a = outer.allocator();

    const lib_v1 = prelude ++
        \\#[lang="copy"] pub trait Copy {} #[lang="drop"] pub trait Drop { fn drop(&mut self); }
        \\pub fn f0(x: i32) -> i32 { x + 1 }
        \\pub fn f1(x: i32) -> i32 { x + 2 }
        \\pub fn f2(x: i32) -> i32 { x + 3 }
        \\pub fn f3(x: i32) -> i32 { x + 4 }
        \\pub fn f4(x: i32) -> i32 { x + 5 }
        \\pub fn f5(x: i32) -> i32 { x + 6 }
    ;
    const lib_v2 = prelude ++
        \\#[lang="copy"] pub trait Copy {} #[lang="drop"] pub trait Drop { fn drop(&mut self); }
        \\pub fn f0(x: i32) -> i32 { x + 1 }
        \\pub fn f1(x: i32) -> i32 { x + 2 }
        \\pub fn f2(x: i32) -> i32 { x + 3 }
        \\pub fn f3(x: i32) -> i32 { x + 4 }
        \\pub fn f4(x: i32) -> i32 { x + 5 }
        \\pub fn f5(x: i32) -> i32 { x + 600 }
    ;
    const b1_src = "pub fn start(x: i32) -> i32 { lib::f0(x) + lib::f1(x) + lib::f2(x) + lib::f3(x) + lib::f4(x) }";
    const b2_src =
        "pub fn start(x: i32) -> i32 { lib::f0(x) + lib::f1(x) + lib::f2(x) + lib::f3(x) + lib::f4(x) + lib::f5(x) }";
    const b3_src = "pub fn start(x: i32) -> i32 { lib::f0(x) + lib::f5(x) }";

    const Reader = struct {
        threadlocal var lib: S = "";

        fn readFile(_: A, file: S) !S {
            if (std.mem.eql(u8, file, "lib.rs")) return lib;
            if (std.mem.eql(u8, file, "b1.rs")) return b1_src;
            if (std.mem.eql(u8, file, "b2.rs")) return b2_src;
            return b3_src;
        }
    };

    const Setup = struct {
        fn buildSaved(out_a: A, wp: *work.WorkPool, target_idx: usize, key_salt: u8) ![]align(16) const u8 {
            var m_arena: Arena = .init(t.allocator);
            defer m_arena.deinit();
            const m = m_arena.allocator();
            Reader.lib = lib_v1;
            var s: Session = try .init(m, &.{});
            const lib_c = try s.add(.{
                .symbols = s.symbols,
                .id = @fromBackingInt(0),
                .name = "lib",
                .file = "lib.rs",
                .read = Reader.readFile,
                .edition = .rust2024,
            });
            const b1_c = try s.add(.{
                .symbols = s.symbols,
                .id = @fromBackingInt(1),
                .name = "b1",
                .file = "b1.rs",
                .read = Reader.readFile,
                .edition = .rust2024,
                .deps = &.{.{ .name = "lib", .crate = lib_c }},
            });
            const b2_c = try s.add(.{
                .symbols = s.symbols,
                .id = @fromBackingInt(2),
                .name = "b2",
                .file = "b2.rs",
                .read = Reader.readFile,
                .edition = .rust2024,
                .deps = &.{.{ .name = "lib", .crate = lib_c }},
            });
            const b3_c = try s.add(.{
                .symbols = s.symbols,
                .id = @fromBackingInt(3),
                .name = "b3",
                .file = "b3.rs",
                .read = Reader.readFile,
                .edition = .rust2024,
                .deps = &.{.{ .name = "lib", .crate = lib_c }},
            });
            var db = try s.queries(@intCast(wp.threadCount()));
            var past: reuse.Past = .{ .key = @splat(71) };
            const found = try check.program(
                m,
                t.allocator,
                &db,
                &.{ .{ .crate = lib_c }, .{ .crate = b1_c }, .{ .crate = b2_c }, .{ .crate = b3_c } },
                .{ .pool = wp },
                &past,
                .graph,
                null,
            );
            try t.expectEqual(0, found.status());
            const root = if (target_idx == 1) b1_c else b2_c;
            const k = try Kept.open(m, t.allocator, &db, &past, @splat(key_salt), &.{}, .{ .pool = wp });
            defer k.close();
            var prod: mono.Product = .{
                .roots = &.{.{ .name = "start", .signature = .{ .uniform = .{ .scalar = .i32, .arity = 1 } } }},
                .kept = try k.keeper(),
            };
            try mono.fromDatabase(m, &db, root, wp, &prod, null);
            _ = try k.finishLocal(m);
            return Built.aligned(out_a, (try k.save(m)).?);
        }
    };

    const b1_bytes = try Setup.buildSaved(a, pool, 1, 81);
    const b2_bytes = try Setup.buildSaved(a, pool, 2, 82);

    var b3_bytes: []align(16) const u8 = &.{};
    {
        var shelf_arena: Arena = .init(t.allocator);
        defer shelf_arena.deinit();
        const shelf_a = shelf_arena.allocator();
        Reader.lib = lib_v1;
        var s: Session = try .init(shelf_a, &.{});
        const lib_c = try s.add(.{
            .symbols = s.symbols,
            .id = @fromBackingInt(0),
            .name = "lib",
            .file = "lib.rs",
            .read = Reader.readFile,
            .edition = .rust2024,
        });
        const b1_c = try s.add(.{
            .symbols = s.symbols,
            .id = @fromBackingInt(1),
            .name = "b1",
            .file = "b1.rs",
            .read = Reader.readFile,
            .edition = .rust2024,
            .deps = &.{.{ .name = "lib", .crate = lib_c }},
        });
        const b2_c = try s.add(.{
            .symbols = s.symbols,
            .id = @fromBackingInt(2),
            .name = "b2",
            .file = "b2.rs",
            .read = Reader.readFile,
            .edition = .rust2024,
            .deps = &.{.{ .name = "lib", .crate = lib_c }},
        });
        const b3_c = try s.add(.{
            .symbols = s.symbols,
            .id = @fromBackingInt(3),
            .name = "b3",
            .file = "b3.rs",
            .read = Reader.readFile,
            .edition = .rust2024,
            .deps = &.{.{ .name = "lib", .crate = lib_c }},
        });
        var db = try s.queries(@intCast(pool.threadCount()));
        var past: reuse.Past = .{ .key = @splat(71) };
        const found = try check.program(
            shelf_a,
            t.allocator,
            &db,
            &.{ .{ .crate = lib_c }, .{ .crate = b1_c }, .{ .crate = b2_c }, .{ .crate = b3_c } },
            .{ .pool = pool },
            &past,
            .graph,
            null,
        );
        try t.expectEqual(0, found.status());
        var shared: Kept.Shared = .{};
        var lanes: ArrayList(*const @import("../types/reads.zig").Reads) = .empty;
        try lanes.appendSlice(shelf_a, past.lanes);
        past.lanes = lanes.items;

        // Target 1: loads b1_bytes (5/6 lib fns), promotes full donor[0].
        {
            var t1_arena: Arena = .init(t.allocator);
            defer t1_arena.deinit();
            const t1_a = t1_arena.allocator();
            const k1 = try Kept.open(t1_a, t.allocator, &db, &past, @splat(81), b1_bytes, .{ .pool = pool });
            defer k1.close();
            shared.join(k1, .{ .panic = try b1_c.options.panics(), .target = null, .code = true });
            var prod1: mono.Product = .{
                .roots = &.{.{ .name = "start", .signature = .{ .uniform = .{ .scalar = .i32, .arity = 1 } } }},
                .kept = try k1.keeper(),
            };
            try mono.fromDatabase(t1_a, &db, b1_c, pool, &prod1, null);
            _ = try k1.finishLocal(t1_a);
            try k1.publish(&shared, &past, &lanes, shelf_a, @backingInt(b1_c.options.id));
            try t.expectEqual(@as(usize, 1), shared.donors.items.len);
        }

        // Target 2: borrows f0..f4 via donor[0], promotes ONLY f5 (1 of 7 units) -> compact subset donor[1]!
        {
            var t2_arena: Arena = .init(t.allocator);
            defer t2_arena.deinit();
            const t2_a = t2_arena.allocator();
            const k2 = try Kept.open(t2_a, t.allocator, &db, &past, @splat(82), b2_bytes, .{ .pool = pool });
            defer k2.close();
            shared.join(k2, .{ .panic = try b2_c.options.panics(), .target = null, .code = true });
            var prod2: mono.Product = .{
                .roots = &.{.{ .name = "start", .signature = .{ .uniform = .{ .scalar = .i32, .arity = 1 } } }},
                .kept = try k2.keeper(),
            };
            try mono.fromDatabase(t2_a, &db, b2_c, pool, &prod2, null);
            _ = try k2.finishLocal(t2_a);
            const full_units = k2.reuse.old.units.len;
            const full_names = k2.reuse.old.names.len;
            try k2.publish(&shared, &past, &lanes, shelf_a, @backingInt(b2_c.options.id));
            try t.expectEqual(@as(usize, 2), shared.donors.items.len);
            try t.expectEqual(@as(usize, 1), shared.donors.items[1].graph.units.len);
            try t.expect(shared.donors.items[1].graph.units.len < full_units);
            try t.expect(shared.donors.items[1].graph.names.len < full_names);
        }

        // Target 3: NO disk cache, borrows f0 from donor[0] and f5 from compact donor[1], saves b3_bytes.
        {
            var t3_arena: Arena = .init(t.allocator);
            defer t3_arena.deinit();
            const t3_a = t3_arena.allocator();
            const k3 = try Kept.open(t3_a, t.allocator, &db, &past, @splat(83), &.{}, .{ .pool = pool });
            defer k3.close();
            shared.join(k3, .{ .panic = try b3_c.options.panics(), .target = null, .code = true });
            var prod3: mono.Product = .{
                .roots = &.{.{ .name = "start", .signature = .{ .uniform = .{ .scalar = .i32, .arity = 1 } } }},
                .kept = try k3.keeper(),
            };
            try mono.fromDatabase(t3_a, &db, b3_c, pool, &prod3, null);
            var lib_donor: usize = 0;
            var lib_made: usize = 0;
            for (k3.used.items) |x| {
                if (db.types.get(x.key).fn_def.def.crate == 0) {
                    if (x.from == .donor) lib_donor += 1 else lib_made += 1;
                }
            }
            try t.expectEqual(@as(usize, 2), lib_donor);
            try t.expectEqual(@as(usize, 0), lib_made);
            _ = try k3.finishLocal(t3_a);
            b3_bytes = try Built.aligned(a, (try k3.save(t3_a)).?);
        }
    }

    // Reload b3_bytes after a 1-line edit to f5: ONLY f5 invalidates, f0 stays held, code matches fresh lib_v2!
    const Reload = struct {
        fn run(
            out_a: A,
            wp: *work.WorkPool,
            lib_src: S,
            prev: []align(16) const u8,
        ) !struct { code: S, lib_held: usize, lib_made: usize } {
            var m_arena: Arena = .init(t.allocator);
            defer m_arena.deinit();
            const m = m_arena.allocator();
            Reader.lib = lib_src;
            var s: Session = try .init(m, &.{});
            const lib_c = try s.add(.{
                .symbols = s.symbols,
                .id = @fromBackingInt(0),
                .name = "lib",
                .file = "lib.rs",
                .read = Reader.readFile,
                .edition = .rust2024,
            });
            const b1_c = try s.add(.{
                .symbols = s.symbols,
                .id = @fromBackingInt(1),
                .name = "b1",
                .file = "b1.rs",
                .read = Reader.readFile,
                .edition = .rust2024,
                .deps = &.{.{ .name = "lib", .crate = lib_c }},
            });
            const b2_c = try s.add(.{
                .symbols = s.symbols,
                .id = @fromBackingInt(2),
                .name = "b2",
                .file = "b2.rs",
                .read = Reader.readFile,
                .edition = .rust2024,
                .deps = &.{.{ .name = "lib", .crate = lib_c }},
            });
            const b3_c = try s.add(.{
                .symbols = s.symbols,
                .id = @fromBackingInt(3),
                .name = "b3",
                .file = "b3.rs",
                .read = Reader.readFile,
                .edition = .rust2024,
                .deps = &.{.{ .name = "lib", .crate = lib_c }},
            });
            var db = try s.queries(@intCast(wp.threadCount()));
            var past: reuse.Past = .{ .key = @splat(71) };
            const found = try check.program(
                m,
                t.allocator,
                &db,
                &.{ .{ .crate = lib_c }, .{ .crate = b1_c }, .{ .crate = b2_c }, .{ .crate = b3_c } },
                .{ .pool = wp },
                &past,
                .graph,
                null,
            );
            try t.expectEqual(0, found.status());
            const k3 = try Kept.open(m, t.allocator, &db, &past, @splat(83), prev, .{ .pool = wp });
            defer k3.close();
            var prod3: mono.Product = .{
                .roots = &.{.{ .name = "start", .signature = .{ .uniform = .{ .scalar = .i32, .arity = 1 } } }},
                .kept = try k3.keeper(),
            };
            try mono.fromDatabase(m, &db, b3_c, wp, &prod3, null);
            var lib_held: usize = 0;
            var lib_made: usize = 0;
            for (k3.used.items) |x| {
                if (db.types.get(x.key).fn_def.def.crate == 0) {
                    if (x.from == .held) lib_held += 1 else lib_made += 1;
                }
            }
            const code = (try @import("../../codegen/x86_64.zig").compileModule(
                m,
                &prod3.module,
                .native,
            )).bytes.items;
            return .{ .code = try out_a.dupe(u8, code), .lib_held = lib_held, .lib_made = lib_made };
        }
    };

    const reload_v1 = try Reload.run(a, pool, lib_v1, b3_bytes);
    try t.expectEqual(@as(usize, 2), reload_v1.lib_held);
    try t.expectEqual(@as(usize, 0), reload_v1.lib_made);

    const reload_v2 = try Reload.run(a, pool, lib_v2, b3_bytes);
    const fresh_v2 = try Reload.run(a, pool, lib_v2, &.{});
    try t.expectEqual(@as(usize, 1), reload_v2.lib_held);
    try t.expectEqual(@as(usize, 1), reload_v2.lib_made);
    try t.expectEqualSlices(u8, fresh_v2.code, reload_v2.code);
}

test "rust.kept parallel chunk save matches single-worker save bit-for-bit and drops faulty rows" {
    const lease = try work.acquirePool(t.io, 4);
    defer lease.release();
    var arena: heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    // Generate 80 distinct functions (> 64 parallel chunk threshold) plus one faulty intrinsic caller.
    var src: ArrayList(u8) = .empty;
    try src.appendSlice(a, prelude);
    try src.appendSlice(a,
        \\#[lang="copy"] trait Copy {} #[lang="drop"] trait Drop { fn drop(&mut self); }
        \\#[rustc_intrinsic] fn blaze_function_digest<T: ?Sized>() -> &'static str;
        \\fn faulty_one() -> i32 { let _ = blaze_function_digest::<fn()>(); 1 }
        \\
    );
    for (0..80) |i| {
        const line = try std.fmt.allocPrint(a, "fn f{d}(x: i32) -> i32 {{ x + {d} }}\n", .{ i, i + 1 });
        try src.appendSlice(a, line);
    }
    try src.appendSlice(a, "fn start(x: i32) -> i32 { faulty_one()");
    for (0..80) |i| {
        const call = try std.fmt.allocPrint(a, " + f{d}(x)", .{i});
        try src.appendSlice(a, call);
    }
    try src.appendSlice(a, " }\n");

    const Save = struct {
        fn run(
            out_a: A,
            source: S,
            wp: *work.WorkPool,
            prev: []align(16) const u8,
            check_serial_match: bool,
        ) !struct {
            saved: []align(16) const u8,
            code: S,
            taken: usize,
            made: usize,
        } {
            var m_arena: heap.ArenaAllocator = .init(t.allocator);
            defer m_arena.deinit();
            const m = m_arena.allocator();
            text = source;
            var s: Session = try .init(m, &.{});
            const c = try s.add(.{
                .symbols = s.symbols,
                .id = @fromBackingInt(0),
                .name = "many",
                .file = "many.rs",
                .read = read,
                .edition = .rust2024,
            });
            var db = try s.queries(@intCast(wp.threadCount()));
            var past: reuse.Past = .{ .key = @splat(5) };
            const found = try check.program(
                m,
                t.allocator,
                &db,
                &.{.{ .crate = c }},
                .{ .pool = wp },
                &past,
                .graph,
                null,
            );
            try t.expectEqual(0, found.status());
            const kept = try Kept.open(m, t.allocator, &db, &past, @splat(13), prev, .{ .pool = wp });
            defer kept.close();
            var product: mono.Product = .{
                .roots = &.{.{ .name = "start", .signature = .{ .uniform = .{ .scalar = .i32, .arity = 1 } } }},
                .kept = try kept.keeper(),
            };
            try mono.fromDatabase(m, &db, c, wp, &product, null);
            kept.watch(product.owners);
            _ = try kept.finish(m);
            var taken: usize = 0;
            var made: usize = 0;
            for (kept.used.items) |x| {
                if (x.from == .held) taken += 1 else made += 1;
            }
            const parts = try kept.save(m);
            const saved = if (parts) |p| try Built.aligned(out_a, p) else prev;
            if (check_serial_match) {
                kept.team = .{};
                const serial_parts = (try kept.save(m)).?;
                const serial_saved = try Built.aligned(m, serial_parts);
                try t.expectEqualSlices(u8, serial_saved, saved);
            }
            const code = (try @import("../../codegen/x86_64.zig").compileModule(
                m,
                &product.module,
                .native,
            )).bytes.items;
            return .{ .saved = saved, .code = try out_a.dupe(u8, code), .taken = taken, .made = made };
        }
    };

    const parallel = try Save.run(a, src.items, lease.pool, &.{}, true);
    // Reloading the parallel-saved file reuses all 81 non-faulty instances (f0..f79 + start), remaking only faulty_one.
    const reload = try Save.run(a, src.items, lease.pool, parallel.saved, false);
    try t.expectEqual(@as(usize, 81), reload.taken);
    try t.expectEqual(@as(usize, 1), reload.made);
    try t.expectEqualSlices(u8, parallel.code, reload.code);
}

test "rust.kept openWithLoadedSeed shelf decode promotes held records zero-copy across target arena deinit" {
    const Arena = @import("../../fast/arena.zig");
    const lease = try work.acquirePool(t.io, 2);
    defer lease.release();
    const pool = lease.pool;
    var outer: Arena = .init(t.allocator);
    defer outer.deinit();
    const a = outer.allocator();

    const lib_src = prelude ++
        \\#[lang="copy"] pub trait Copy {} #[lang="drop"] pub trait Drop { fn drop(&mut self); }
        \\pub fn lib_one(x: i32) -> i32 { x + 1 }
        \\pub fn lib_two(x: i32) -> i32 { x + 2 }
    ;
    const bin1_src = "pub fn start(x: i32) -> i32 { lib::lib_one(x) + lib::lib_two(x) }";
    const bin2_src = "pub fn start(x: i32) -> i32 { lib::lib_one(x) + lib::lib_two(x) + 10 }";
    const Reader = struct {
        fn readFile(_: A, file: S) !S {
            if (std.mem.eql(u8, file, "lib.rs")) return lib_src;
            if (std.mem.eql(u8, file, "bin1.rs")) return bin1_src;
            return bin2_src;
        }
    };

    const shared_key: reuse.Key = @splat(41);
    var seed_bytes: []align(16) const u8 = &.{};
    var s: Session = try .init(a, &.{});
    const lib_c = try s.add(.{
        .symbols = s.symbols,
        .id = @fromBackingInt(0),
        .name = "lib",
        .file = "lib.rs",
        .read = Reader.readFile,
        .edition = .rust2024,
    });
    const b1_c = try s.add(.{
        .symbols = s.symbols,
        .id = @fromBackingInt(1),
        .name = "bin1",
        .file = "bin1.rs",
        .read = Reader.readFile,
        .edition = .rust2024,
        .deps = &.{.{ .name = "lib", .crate = lib_c }},
    });
    const b2_c = try s.add(.{
        .symbols = s.symbols,
        .id = @fromBackingInt(2),
        .name = "bin2",
        .file = "bin2.rs",
        .read = Reader.readFile,
        .edition = .rust2024,
        .deps = &.{.{ .name = "lib", .crate = lib_c }},
    });
    var db = try s.queries(@intCast(pool.threadCount()));
    var past: reuse.Past = .{ .key = @splat(43) };
    const found = try check.program(
        a,
        t.allocator,
        &db,
        &.{ .{ .crate = lib_c }, .{ .crate = b1_c }, .{ .crate = b2_c } },
        .{ .pool = pool },
        &past,
        .graph,
        null,
    );
    try t.expectEqual(0, found.status());
    {
        var cold_arena: Arena = .init(t.allocator);
        defer cold_arena.deinit();
        const m = cold_arena.allocator();
        const k = try Kept.open(m, t.allocator, &db, &past, @splat(45), &.{}, .{ .pool = pool });
        defer k.close();
        var prod: mono.Product = .{
            .roots = &.{.{ .name = "start", .signature = .{ .uniform = .{ .scalar = .i32, .arity = 1 } } }},
            .kept = try k.keeper(),
        };
        try mono.fromDatabase(m, &db, b1_c, pool, &prod, null);
        _ = try k.finishLocal(m);
        seed_bytes = try Built.aligned(a, (try k.saveShared(m, shared_key, 1, null)).?);
    }

    var shelf_arena: Arena = .init(t.allocator);
    defer shelf_arena.deinit();
    const shelf_a = shelf_arena.allocator();
    var lanes: ArrayList(*const @import("../types/reads.zig").Reads) = .empty;
    try lanes.appendSlice(shelf_a, past.lanes);
    past.lanes = lanes.items;
    var lookup = try reuse.Lookup.init(shelf_a, &past.facts.?);
    const loaded = (try Kept.loadSeed(
        shelf_a,
        t.allocator,
        &db,
        past.facts.?,
        &lookup,
        shared_key,
        1,
        seed_bytes,
        .{ .pool = pool },
        &lanes,
    )).?;
    past.lanes = lanes.items;
    var shared: Kept.Shared = .{};
    const scope1: reuse.Scope = .{ .limit = 1, .extra = 1 };
    const scope2: reuse.Scope = .{ .limit = 1, .extra = 2 };

    // Target 1 decodes LoadedSeed rows directly into shelf_a, publishes zero-copy, then releases its entire target
    // arena.
    {
        var target_arena: Arena = .init(t.allocator);
        defer target_arena.deinit();
        const target_a = target_arena.allocator();
        const k1 = try Kept.openWithLoadedSeed(
            target_a,
            t.allocator,
            &db,
            &past,
            @splat(47),
            scope1,
            &loaded,
            shelf_a,
            .{ .pool = pool },
        );
        defer k1.close();
        try t.expect(k1.decode_in_shelf);
        shared.join(k1, .{ .panic = try b1_c.options.panics(), .target = null, .code = true });
        var prod1: mono.Product = .{
            .roots = &.{.{ .name = "start", .signature = .{ .uniform = .{ .scalar = .i32, .arity = 1 } } }},
            .kept = try k1.keeper(),
        };
        try mono.fromDatabase(target_a, &db, b1_c, pool, &prod1, null);
        _ = try k1.finishLocal(target_a);
        try k1.publish(&shared, &past, &lanes, shelf_a, 1);
        try t.expectEqual(@as(usize, 2), shared.entries.count());
    }

    // Target 2 runs AFTER Target 1's arena is completely freed, reusing Target 1's zero-copy promoted `.donor` records
    // and saving its own instances-1 via the bulk-prefix fast path.
    var target2_arena: Arena = .init(t.allocator);
    defer target2_arena.deinit();
    const target2_a = target2_arena.allocator();
    const k2 = try Kept.openWithLoadedSeed(
        target2_a,
        t.allocator,
        &db,
        &past,
        @splat(49),
        scope2,
        &loaded,
        shelf_a,
        .{ .pool = pool },
    );
    defer k2.close();
    shared.join(k2, .{ .panic = try b2_c.options.panics(), .target = null, .code = true });
    var prod2: mono.Product = .{
        .roots = &.{.{ .name = "start", .signature = .{ .uniform = .{ .scalar = .i32, .arity = 1 } } }},
        .kept = try k2.keeper(),
    };
    try mono.fromDatabase(target2_a, &db, b2_c, pool, &prod2, null);
    _ = try k2.finishLocal(target2_a);
    var donor_lib: usize = 0;
    for (k2.used.items) |x| {
        if (db.types.get(x.key).fn_def.def.crate == 0 and x.from == .donor) donor_lib += 1;
    }
    try t.expectEqual(@as(usize, 2), donor_lib);
    const saved2 = (try k2.save(target2_a)).?;
    try t.expect(saved2.len != 0);
}

test "rust.kept type_name, type_id, reflection, providers, and addressed methods persist with zero lost and invalidate" {
    const lease = try work.acquirePool(t.io, 2);
    defer lease.release();
    const pool = lease.pool;
    var arena: heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    const base = prelude ++
        \\#[lang="copy"] trait Copy {} #[lang="drop"] trait Drop { fn drop(&mut self); }
        \\#[rustc_intrinsic] fn type_name<T: ?Sized>() -> &'static str;
        \\#[rustc_intrinsic] const fn type_id<T: ?Sized>() -> u128;
        \\#[rustc_intrinsic] const fn type_id_fields(id: u128, variant: usize) -> usize;
        \\#[rustc_intrinsic] const fn blaze_type_name_of(id: u128) -> &'static str;
        \\mod inner {
        \\    pub struct Marker { pub a: i32, pub b: i32 }
        \\}
        \\use inner::Marker;
        \\trait Apply { fn apply(x: i32) -> i32; }
        \\struct PlusOne;
        \\impl Apply for PlusOne { fn apply(x: i32) -> i32 { x + 1 } }
        \\mod imp { extern "C" { pub fn ext_hook(x: i32) -> i32; } }
        \\#[no_mangle]
        \\pub extern "C" fn ext_hook(x: i32) -> i32 { x + 7 }
        \\fn ask_name() -> i32 {
        \\    let s: &str = type_name::<Marker>();
        \\    unsafe { *(s as *const str as *const u8) as i32 }
        \\}
        \\fn ask_id() -> i32 {
        \\    const ID: u128 = type_id::<Marker>();
        \\    const FIELDS: usize = type_id_fields(ID, 0);
        \\    const DIAG: &str = blaze_type_name_of(ID);
        \\    let b = unsafe { *(DIAG as *const str as *const u8) as i32 };
        \\    (ID as i32) ^ (FIELDS as i32) ^ b
        \\}
        \\fn ask_closure_id() -> i32 {
        \\    fn of<T>(_: &T) -> i32 { type_id::<T>() as i32 }
        \\    let c = |v: i32| v + 1;
        \\    of(&c)
        \\}
        \\fn ask_addressed(x: i32) -> i32 {
        \\    let fp: fn(i32) -> i32 = <PlusOne as Apply>::apply;
        \\    fp(x) + <PlusOne as Apply>::apply(x)
        \\}
        \\fn ask_hook(x: i32) -> i32 { unsafe { imp::ext_hook(x) } }
        \\fn start(x: i32) -> i32 {
        \\    ask_name() + ask_id() + ask_closure_id() + ask_addressed(x) + ask_hook(x)
        \\}
    ;

    // 1. Cold build saves with zero lost instances and unlocks `k.proof`.
    const cold: Built = try .of(a, pool, base, .{}, .asked);
    try t.expect(cold.left.instances.len != 0);

    // 2. Unchanged reload hits 100% cache (made == "", k.proof held == true) and matches cold code bit-for-bit.
    const warm: Built = try .of(a, pool, base, cold.left, .asked);
    try t.expect(warm.held);
    try t.expectEqualStrings("", warm.made);
    try t.expect(warm.taken >= 6);
    try t.expectEqualSlices(u8, cold.code, warm.code);

    // 3. Renaming enclosing module (`mod inner` -> `mod renamed`) invalidates `type_name` and `type_id` callers.
    const renamed = try std.mem.replaceOwned(
        u8,
        a,
        base,
        "mod inner {\n    pub struct Marker { pub a: i32, pub b: i32 }\n}\nuse inner::Marker;",
        "mod renamed {\n    pub struct Marker { pub a: i32, pub b: i32 }\n}\nuse renamed::Marker;",
    );
    const inc_renamed: Built = try .of(a, pool, renamed, cold.left, .asked);
    const fresh_renamed: Built = try .of(a, pool, renamed, .{}, .asked);
    try t.expect(!inc_renamed.held);
    try t.expectEqualSlices(u8, fresh_renamed.code, inc_renamed.code);

    // 4. Changing struct fields invalidates reflected `type_id_fields`.
    const extra_field = try std.mem.replaceOwned(
        u8,
        a,
        base,
        "pub struct Marker { pub a: i32, pub b: i32 }",
        "pub struct Marker { pub a: i32, pub b: i32, pub c: i32 }",
    );
    const inc_field: Built = try .of(a, pool, extra_field, cold.left, .asked);
    const fresh_field: Built = try .of(a, pool, extra_field, .{}, .asked);
    try t.expectEqualSlices(u8, fresh_field.code, inc_field.code);

    // 5. Inserting an earlier sibling closure shifts repeat index for `TypeId` and invalidates soundly.
    const shifted = try std.mem.replaceOwned(
        u8,
        a,
        base,
        "    let c = |v: i32| v + 1;\n    of(&c)",
        "    let _pre = |v: i32| v;\n    let c = |v: i32| v + 1;\n    of(&c)",
    );
    const inc_shifted: Built = try .of(a, pool, shifted, cold.left, .asked);
    const fresh_shifted: Built = try .of(a, pool, shifted, .{}, .asked);
    try t.expectEqualSlices(u8, fresh_shifted.code, inc_shifted.code);

    // 6. Changing the `#[no_mangle]` provider symbol invalidates `ask_hook` soundly.
    const swapped_hook = try std.mem.replaceOwned(
        u8,
        a,
        base,
        "#[no_mangle]\npub extern \"C\" fn ext_hook(x: i32) -> i32 { x + 7 }",
        "#[export_name = \"other_hook\"]\npub extern \"C\" fn ext_hook_old(x: i32) -> i32 { x + 7 }\n#[no_mangle]\npub extern \"C\" fn ext_hook(x: i32) -> i32 { x + 99 }",
    );
    const inc_hook: Built = try .of(a, pool, swapped_hook, cold.left, .asked);
    const fresh_hook: Built = try .of(a, pool, swapped_hook, .{}, .asked);
    try t.expectEqualSlices(u8, fresh_hook.code, inc_hook.code);
    try t.expect(!std.mem.eql(u8, cold.code, fresh_hook.code));
}

test "rust.kept preserves Machine metadata (vendor, touches, one, cfi) across instances-1 reload" {
    const ssa = @import("../../ir/ssa/mod.zig");
    const opt = @import("../../ir/opt.zig");
    const lease = try work.acquirePool(t.io, 2);
    defer lease.release();
    const pool = lease.pool;
    var arena: heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    const source = prelude ++
        \\#[lang="copy"] trait Copy {} #[lang="drop"] trait Drop { fn drop(&mut self); }
        \\#[rustc_builtin_macro] macro_rules! asm { () => {} }
        \\#[repr(simd)] struct V([i32; 4]);
        \\#[repr(simd)] struct F([f32; 4]);
        \\impl Copy for V {}
        \\impl Copy for F {}
        \\unsafe extern "llvm-intrinsic" {
        \\    #[link_name = "llvm.x86.ssse3.pshuf.b.128"] fn pshufb(_: V, _: V) -> V;
        \\    #[link_name = "llvm.x86.sse2.cvtps2dq"] fn cvt(_: F) -> V;
        \\}
        \\#[inline(never)] #[unsafe(no_mangle)] #[target_feature(enable = "ssse3")]
        \\pub unsafe fn shuffle(x: V, m: V) -> V { unsafe { pshufb(x, m) } }
        \\#[inline(never)]
        \\unsafe fn convert(x: F) -> V { unsafe { cvt(x) } }
        \\#[inline(never)]
        \\fn pure_add(x: i32) -> i32 {
        \\    let mut out = x;
        \\    unsafe { asm!("add {0:e}, 1", inout(reg) out, options(pure, nomem, nostack)); }
        \\    out
        \\}
        \\fn start(x: i32) -> i32 {
        \\    let s = unsafe { shuffle(V([x, 1, 2, 3]), V([0, 1, 2, 3])) };
        \\    let c = unsafe { convert(F([1.5, 2.5, 3.5, 4.5])) };
        \\    s.0[0] + c.0[0] + pure_add(x)
        \\}
    ;

    const Run = struct {
        fn one(
            out_a: A,
            p: *work.WorkPool,
            src: S,
            last: Left,
        ) !struct {
            left: Left,
            held: bool,
            made: usize,
            taken: usize,
            needs_machines: []const ssa.Machine,
            shuffle_encoded: usize,
        } {
            var run_arena: heap.ArenaAllocator = .init(t.allocator);
            defer run_arena.deinit();
            const mem = run_arena.allocator();
            text = src;
            var s: Session = try .init(mem, &.{});
            const c = try s.add(.{
                .symbols = s.symbols,
                .id = @fromBackingInt(0),
                .name = "small",
                .file = "small.rs",
                .read = read,
                .edition = .rust2024,
            });
            var db = try s.queries(@intCast(p.threadCount()));
            var past: reuse.Past = .{ .key = @splat(11), .bytes = last.checked };
            const found = try check.program(
                mem,
                t.allocator,
                &db,
                &.{.{ .crate = c, .known = false }},
                .{ .pool = p },
                &past,
                .graph,
                null,
            );
            try t.expectEqual(0, found.status());
            const kept = try Kept.open(mem, t.allocator, &db, &past, @splat(13), last.instances, .{ .pool = p });
            defer kept.close();
            const held = kept.proof != null;
            var product: mono.Product = .{
                .target = .sysv,
                .roots = &.{.{ .name = "start", .signature = .{ .uniform = .{ .scalar = .i32, .arity = 1 } } }},
                .kept = try kept.keeper(),
            };
            try mono.fromDatabase(mem, &db, c, p, &product, null);
            kept.watch(product.owners);
            _ = try kept.finish(mem);
            var made: usize = 0;
            var taken: usize = 0;
            var needs_machines: ArrayList(ssa.Machine) = .empty;
            for (kept.used.items) |x| {
                if (x.from == .made) made += 1 else taken += 1;
                for (x.record.needs) |need| switch (need) {
                    .machine => |m| {
                        var copy_m = m.code;
                        copy_m.code = try out_a.dupe(u8, m.code.code);
                        copy_m.refs = &.{};
                        copy_m.fields = &.{};
                        const cfi_copy = try out_a.alloc(ssa.Machine.Cfi, m.code.cfi.len);
                        for (m.code.cfi, cfi_copy) |entry, *dst| {
                            dst.* = entry;
                            dst.cfa = try out_a.dupe(u8, entry.cfa);
                        }
                        copy_m.cfi = cfi_copy;
                        try needs_machines.append(out_a, copy_m);
                    },
                    else => {},
                };
            }
            _ = try opt.optimizeModule(mem, &product.module);
            var shuffle_encoded: usize = 0;
            for (product.owners, 0..) |d, i| {
                if (d.isMade()) continue;
                const cr = db.crates.unkept[d.crate];
                if (!std.mem.eql(u8, cr.symbols.get(cr.column(d, .name)), "shuffle")) continue;
                const f = &product.module.functions.items[i];
                if (f.machine == null) {
                    shuffle_encoded += std.mem.countScalar(ssa.Op, f.insts.items(.op), .encoded);
                }
            }
            var left = last;
            if (past.left) |x| left.checked = try Built.aligned(out_a, &.{x});
            if (try kept.save(mem)) |parts| left.instances = try Built.aligned(out_a, parts);
            return .{
                .left = left,
                .held = held,
                .made = made,
                .taken = taken,
                .needs_machines = try needs_machines.toOwnedSlice(out_a),
                .shuffle_encoded = shuffle_encoded,
            };
        }
    };

    const cold = try Run.one(a, pool, source, .{});
    try t.expect(cold.left.instances.len != 0);
    try t.expectEqual(@as(usize, 3), cold.needs_machines.len);
    try t.expectEqual(@as(usize, 1), cold.shuffle_encoded);

    const warm = try Run.one(a, pool, source, cold.left);
    try t.expect(warm.held);
    try t.expectEqual(@as(usize, 0), warm.made);
    try t.expect(warm.taken >= 4);
    try t.expectEqual(cold.needs_machines.len, warm.needs_machines.len);
    try t.expectEqual(@as(usize, 1), warm.shuffle_encoded);

    var saw_vendor_one = false;
    var saw_vendor_fallback = false;
    var saw_declared_pure = false;
    for (cold.needs_machines, warm.needs_machines) |cm, wm| {
        try t.expectEqualSlices(u8, cm.code, wm.code);
        try t.expectEqual(cm.alignment, wm.alignment);
        try t.expectEqual(cm.frame, wm.frame);
        try t.expectEqual(cm.text, wm.text);
        try t.expectEqual(cm.vendor, wm.vendor);
        try t.expectEqual(cm.touches, wm.touches);
        try t.expectEqual(cm.one != null, wm.one != null);
        if (cm.one) |co| {
            const wo = wm.one.?;
            try t.expectEqual(co.code, wo.code);
            try t.expectEqual(co.words, wo.words);
            try t.expectEqual(co.swapped, wo.swapped);
            try t.expectEqual(co.count, wo.count);
            try t.expectEqualSlices(ssa.Machine.One.Part, co.in[0..co.count], wo.in[0..wo.count]);
            try t.expectEqual(co.out, wo.out);
        }
        try t.expectEqual(cm.cfi.len, wm.cfi.len);
        for (cm.cfi, wm.cfi) |cc, wc| {
            try t.expectEqual(cc.start, wc.start);
            try t.expectEqual(cc.end, wc.end);
            try t.expectEqual(cc.simple, wc.simple);
            try t.expectEqualSlices(u8, cc.cfa, wc.cfa);
        }
        if (cm.vendor and cm.touches == .registers and cm.one != null) saw_vendor_one = true;
        if (cm.vendor and cm.touches == .unknown and cm.one == null) saw_vendor_fallback = true;
        if (!cm.vendor and cm.touches == .declared_pure) saw_declared_pure = true;
    }
    try t.expect(saw_vendor_one);
    try t.expect(saw_vendor_fallback);
    try t.expect(saw_declared_pure);
}
