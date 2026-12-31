//! End-to-end whole-program devirtualization tests covering closed 1-type and 3-type dispatch,
//! wrapper inlining, upcasts, openness rules, `#[track_caller]`, crate visibility, absent objects,
//! specialization, determinism, and incremental cache invalidation.
const std = @import("std");
const t = std.testing;
const ssa = @import("../../ir/ssa/mod.zig");
const opt = @import("../../ir/opt.zig");
const devirt = opt.testing.devirt;
const calling = @import("../../codegen/tests/calling.zig");
const native = @import("../../codegen/native.zig");
const x86_64 = @import("../../codegen/x86_64.zig");
const compile = @import("../compile.zig");
const check = @import("../check.zig");
const mono = @import("../mono/mod.zig");
const session = @import("../session.zig");
const bodies = @import("../body/mod.zig");
const reuse = @import("../reuse.zig");
const Kept = @import("../kept.zig").Kept;
const work = @import("../../fast/work_pool.zig");
const A = std.mem.Allocator;
const S = []const u8;
const heap = std.heap;
const mem = std.mem;

const dyn_prelude =
    \\#![feature(no_core, lang_items, specialization)]
    \\#![no_core]
    \\#![no_main]
    \\#[lang="pointee_sized"] pub trait PointeeSized {}
    \\#[lang="meta_sized"] pub trait MetaSized: PointeeSized {}
    \\#[lang="sized"] pub trait Sized: MetaSized {}
    \\#[lang="copy"] pub trait Copy {}
    \\#[lang="destruct"] pub trait Destruct {}
    \\#[lang="freeze"] pub unsafe trait Freeze {}
    \\#[lang="drop"] pub trait Drop { fn drop(&mut self); }
    \\#[lang="drop_glue"] fn drop_glue<T: PointeeSized>(_: &mut T) {}
    \\#[lang="unsize"] pub trait Unsize<T: PointeeSized>: PointeeSized {}
    \\#[lang="coerce_unsized"] pub trait CoerceUnsized<T: PointeeSized>: Sized {}
    \\impl<'a, 'b: 'a, T: PointeeSized + Unsize<U>, U: PointeeSized> CoerceUnsized<&'a U> for &'b T {}
    \\impl<'a, 'b: 'a, T: PointeeSized + Unsize<U>, U: PointeeSized> CoerceUnsized<*const U> for &'b T {}
    \\impl<T: PointeeSized + Unsize<U>, U: PointeeSized> CoerceUnsized<*const U> for *const T {}
    \\#[lang="dispatch_from_dyn"] pub trait DispatchFromDyn<T>: Sized {}
    \\impl<'a, T: PointeeSized + Unsize<U>, U: PointeeSized> DispatchFromDyn<&'a U> for &'a T {}
    \\#[lang="legacy_receiver"] pub trait LegacyReceiver: PointeeSized {}
    \\impl<T: PointeeSized> LegacyReceiver for &T {}
    \\impl Copy for i32 {}
    \\impl Copy for u64 {}
    \\impl Copy for bool {}
    \\impl<T: PointeeSized> Copy for &T {}
    \\impl<T: PointeeSized> Copy for *const T {}
    \\impl<T: PointeeSized> Copy for *mut T {}
    \\
;

const lib_prelude =
    \\#![feature(no_core, lang_items, specialization)]
    \\#![no_core]
    \\#[lang="pointee_sized"] pub trait PointeeSized {}
    \\#[lang="meta_sized"] pub trait MetaSized: PointeeSized {}
    \\#[lang="sized"] pub trait Sized: MetaSized {}
    \\#[lang="copy"] pub trait Copy {}
    \\#[lang="destruct"] pub trait Destruct {}
    \\#[lang="freeze"] pub unsafe trait Freeze {}
    \\#[lang="drop"] pub trait Drop { fn drop(&mut self); }
    \\#[lang="drop_glue"] fn drop_glue<T: PointeeSized>(_: &mut T) {}
    \\#[lang="unsize"] pub trait Unsize<T: PointeeSized>: PointeeSized {}
    \\#[lang="coerce_unsized"] pub trait CoerceUnsized<T: PointeeSized>: Sized {}
    \\impl<'a, 'b: 'a, T: PointeeSized + Unsize<U>, U: PointeeSized> CoerceUnsized<&'a U> for &'b T {}
    \\impl<'a, 'b: 'a, T: PointeeSized + Unsize<U>, U: PointeeSized> CoerceUnsized<*const U> for &'b T {}
    \\impl<T: PointeeSized + Unsize<U>, U: PointeeSized> CoerceUnsized<*const U> for *const T {}
    \\#[lang="dispatch_from_dyn"] pub trait DispatchFromDyn<T>: Sized {}
    \\impl<'a, T: PointeeSized + Unsize<U>, U: PointeeSized> DispatchFromDyn<&'a U> for &'a T {}
    \\#[lang="legacy_receiver"] pub trait LegacyReceiver: PointeeSized {}
    \\impl<T: PointeeSized> LegacyReceiver for &T {}
    \\impl Copy for i32 {}
    \\impl Copy for u64 {}
    \\impl Copy for bool {}
    \\impl<T: PointeeSized> Copy for &T {}
    \\impl<T: PointeeSized> Copy for *const T {}
    \\impl<T: PointeeSized> Copy for *mut T {}
    \\
;

fn compileSingle(a: A, body: S, product: *mono.Product) !void {
    const source = try mem.concat(a, u8, &.{ dyn_prelude, body });
    errdefer if (product.said.fault) |fault| std.debug.print("devirt fault: {s}\n", .{fault});
    try compile.single(a, source, null, product);
}

fn findFnByName(db: *const session.Database, product: *const mono.Product, name: S) ?usize {
    for (product.owners, 0..) |d, i| {
        if (d.isMade()) continue;
        const c = db.crates.unkept[d.crate];
        if (mem.eql(u8, c.symbols.get(c.column(d, .name)), name)) return i;
    }
    return null;
}

fn countOp(f: *const ssa.Function, op: ssa.Op) usize {
    return mem.countScalar(ssa.Op, f.insts.items(.op), op);
}

fn findSiteId(f: *const ssa.Function) ?u32 {
    for (f.insts.items(.op), f.insts.items(.aux)) |op, aux| {
        if (op == .load32 and aux != ssa.NONE) return aux;
    }
    return null;
}

test "rust.devirt 1-type dyn becomes direct call and inlines" {
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var product: mono.Product = .{
        .roots = &.{.{ .name = "run", .signature = .{ .uniform = .{ .scalar = .i32, .arity = 1 } } }},
    };
    try compileSingle(a,
        \\trait Add { fn add(&self, x: i32) -> i32; }
        \\struct Inc(i32);
        \\impl Add for Inc { fn add(&self, x: i32) -> i32 { x + self.0 } }
        \\#[inline(never)] fn dispatch(a: &dyn Add, x: i32) -> i32 { a.add(x) }
        \\pub fn run(x: i32) -> i32 { let inc = Inc(10); dispatch(&inc, x) }
    , &product);
    try t.expectEqual(@as(usize, 1), product.module.devirt.sites.len);
    try t.expect(product.module.devirt.sites[0].closed);
    try t.expectEqual(@as(u32, 1), product.module.devirt.sites[0].concrete_count);

    _ = try opt.optimizeModule(a, &product.module);
    try ssa.validateModule(a, &product.module);
    // Every virtual call in the module devirtualized and inlined cleanly.
    for (product.module.functions.items) |*f| {
        if (!f.absent()) try t.expectEqual(@as(usize, 0), countOp(f, .call_indirect));
    }
    var code = try calling.publish(a, &product.module);
    defer code.deinit();
    const run = try code.getFn(*const fn (i32) callconv(.c) i32, 0);
    try t.expectEqual(@as(i32, 52), run(42));
}

test "rust.devirt 3-type dyn emits guarded compare chain with dyn fallback last" {
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var product: mono.Product = .{
        .roots = &.{.{ .name = "run", .signature = .{ .uniform = .{ .scalar = .i32, .arity = 1 } } }},
    };
    try compileSingle(a,
        \\trait Op { fn apply(&self, x: i32) -> i32; }
        \\struct A; struct B; struct C;
        \\impl Op for A { fn apply(&self, x: i32) -> i32 { x + 1 } }
        \\impl Op for B { fn apply(&self, x: i32) -> i32 { x + 20 } }
        \\impl Op for C { fn apply(&self, x: i32) -> i32 { x + 300 } }
        \\#[inline(never)] fn call_op(o: &dyn Op, x: i32) -> i32 { o.apply(x) }
        \\pub fn run(k: i32) -> i32 {
        \\    let a = A; let b = B; let c = C;
        \\    let obj: &dyn Op = if k == 0 { &a } else if k == 1 { &b } else { &c };
        \\    call_op(obj, 5)
        \\}
    , &product);
    try t.expectEqual(@as(usize, 1), product.module.devirt.sites.len);
    try t.expect(product.module.devirt.sites[0].closed);
    try t.expectEqual(@as(u32, 3), product.module.devirt.sites[0].concrete_count);

    // Find `call_op` (the function with a `call_indirect`) before optimization.
    const dispatch_id = for (product.module.functions.items, 0..) |*f, idx| {
        if (countOp(f, .call_indirect) == 1) break idx;
    } else return error.MissingVirtualCall;

    // Check single-step devirt emits 3 direct calls and keeps 1 fallback call_indirect.
    var cloned = product.module;
    cloned.functions = try product.module.functions.clone(a);
    for (cloned.functions.items) |*f| f.* = try f.clone(a);
    try t.expectEqual(@as(u32, 1), try devirt.run(a, &cloned, dispatch_id));
    try t.expectEqual(@as(usize, 3), countOp(&cloned.functions.items[dispatch_id], .call));
    try t.expectEqual(@as(usize, 1), countOp(&cloned.functions.items[dispatch_id], .call_indirect));

    // Full optimization inlines all 3 arms while keeping the sound fallback arm.
    _ = try opt.optimizeModule(a, &product.module);
    try ssa.validateModule(a, &product.module);
    try t.expectEqual(@as(usize, 1), countOp(&product.module.functions.items[dispatch_id], .call_indirect));
    try t.expectEqual(@as(usize, 0), countOp(&product.module.functions.items[dispatch_id], .call));

    var code = try calling.publish(a, &product.module);
    defer code.deinit();
    const run = try code.getFn(*const fn (i32) callconv(.c) i32, 0);
    try t.expectEqual(@as(i32, 6), run(0));
    try t.expectEqual(@as(i32, 25), run(1));
    try t.expectEqual(@as(i32, 305), run(2));
}

test "rust.devirt open objects (cdylib, dlopen, LoadLibrary, foreign edge) stay virtual with exact reasons" {
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    // 1. cdylib / library stays open with `.library`.
    {
        var product: mono.Product = .{ .library = true };
        try compileSingle(a,
            \\trait T { fn f(&self) -> i32; }
            \\struct S;
            \\impl T for S { fn f(&self) -> i32 { 7 } }
            \\#[inline(never)] fn go(t: &dyn T) -> i32 { t.f() }
            \\#[unsafe(no_mangle)] pub extern "C" fn entry() -> i32 { let s = S; go(&s) }
        , &product);
        try t.expectEqual(ssa.Devirt.OpenReason.library, product.module.devirt.program_open);
        try t.expectEqual(ssa.Devirt.OpenReason.library, product.module.devirt.sites[0].open);
        _ = try opt.optimizeModule(a, &product.module);
        var indirects: usize = 0;
        for (product.module.functions.items) |*f| {
            if (!f.absent()) {
                indirects += countOp(f, .call_indirect);
            }
        }
        try t.expect(indirects >= 1);
    }

    // 2. Dynamic loader (`dlopen` and `LoadLibraryA`) opens every object with `.dynamic_loader`.
    for ([_]S{ "dlopen", "LoadLibraryA" }) |loader| {
        var product: mono.Product = .{
            .roots = &.{.{ .name = "run", .signature = .{ .uniform = .{ .scalar = .i32, .arity = 1 } } }},
        };
        const body = try std.fmt.allocPrint(a,
            \\unsafe extern "C" {{ fn {s}(p: *const u8) -> *const u8; }}
            \\trait T {{ fn f(&self) -> i32; }}
            \\struct S;
            \\impl T for S {{ fn f(&self) -> i32 {{ 9 }} }}
            \\#[inline(never)] fn go(t: &dyn T) -> i32 {{ t.f() }}
            \\pub fn run(x: i32) -> i32 {{
            \\    if x == 99 {{ unsafe {{ let _ = {s}(0 as *const u8); }} }}
            \\    let s = S;
            \\    go(&s)
            \\}}
        , .{ loader, loader });
        try compileSingle(a, body, &product);
        try t.expectEqual(ssa.Devirt.OpenReason.dynamic_loader, product.module.devirt.program_open);
        try t.expectEqual(ssa.Devirt.OpenReason.dynamic_loader, product.module.devirt.sites[0].open);
    }

    // 3. FFI-edge dyn opens ONLY that trait (`.foreign_edge`), while an unrelated trait in the same program closes.
    {
        var product: mono.Product = .{
            .roots = &.{.{ .name = "run", .signature = .{ .uniform = .{ .scalar = .i32, .arity = 1 } } }},
        };
        try compileSingle(a,
            \\trait Edge { fn e(&self) -> i32; }
            \\trait Local { fn l(&self) -> i32; }
            \\struct E; struct L;
            \\impl Edge for E { fn e(&self) -> i32 { 11 } }
            \\impl Local for L { fn l(&self) -> i32 { 22 } }
            \\#[inline(never)] extern "C" fn take_edge(x: *const dyn Edge) -> i32 { unsafe { (*x).e() } }
            \\#[inline(never)] fn take_local(x: &dyn Local) -> i32 { x.l() }
            \\pub fn run(x: i32) -> i32 {
            \\    let e = E; let l = L;
            \\    take_edge(&e as *const dyn Edge) + take_local(&l) + x
            \\}
        , &product);
        try t.expectEqual(ssa.Devirt.OpenReason.none, product.module.devirt.program_open);
        try t.expectEqual(@as(usize, 2), product.module.devirt.sites.len);
        var saw_foreign_open = false;
        var saw_local_closed = false;
        for (product.module.devirt.sites) |site| {
            if (site.open == .foreign_edge and !site.closed) saw_foreign_open = true;
            if (site.open == .none and site.closed and site.concrete_count == 1) saw_local_closed = true;
        }
        try t.expect(saw_foreign_open);
        try t.expect(saw_local_closed);
    }
}

test "rust.devirt upcast dyn Sub to dyn Super propagates concrete types and openness" {
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    // 1. 1-type only unsized to dyn Sub, upcast to dyn Super -> dyn Super closes with 1 type and devirtualizes!
    {
        var product: mono.Product = .{
            .roots = &.{.{ .name = "run", .signature = .{ .uniform = .{ .scalar = .i32, .arity = 1 } } }},
        };
        try compileSingle(a,
            \\trait Super { fn base(&self, x: i32) -> i32; }
            \\trait Sub: Super { fn extra(&self) -> i32; }
            \\struct Impl(i32);
            \\impl Super for Impl { fn base(&self, x: i32) -> i32 { x + self.0 } }
            \\impl Sub for Impl { fn extra(&self) -> i32 { self.0 * 2 } }
            \\#[inline(never)] fn call_super(s: &dyn Super, x: i32) -> i32 { s.base(x) }
            \\#[inline(never)] fn up(s: &dyn Sub, x: i32) -> i32 { call_super(s, x) }
            \\pub fn run(x: i32) -> i32 { let v = Impl(7); up(&v, x) }
        , &product);
        try t.expectEqual(@as(usize, 1), product.module.devirt.sites.len);
        try t.expect(product.module.devirt.sites[0].closed);
        try t.expectEqual(@as(u32, 1), product.module.devirt.sites[0].concrete_count);
        _ = try opt.optimizeModule(a, &product.module);
        for (product.module.functions.items) |*f| {
            if (!f.absent()) try t.expectEqual(@as(usize, 0), countOp(f, .call_indirect));
        }
        var code = try calling.publish(a, &product.module);
        defer code.deinit();
        const run = try code.getFn(*const fn (i32) callconv(.c) i32, 0);
        try t.expectEqual(@as(i32, 19), run(12));
    }

    // 2. Open dyn Sub upcast to dyn Super propagates `.foreign_edge` openness to dyn Super.
    {
        var product: mono.Product = .{
            .roots = &.{.{ .name = "run", .signature = .{ .uniform = .{ .scalar = .i32, .arity = 1 } } }},
        };
        try compileSingle(a,
            \\trait Super { fn base(&self) -> i32; }
            \\trait Sub: Super { fn extra(&self) -> i32; }
            \\struct Impl;
            \\impl Super for Impl { fn base(&self) -> i32 { 3 } }
            \\impl Sub for Impl { fn extra(&self) -> i32 { 4 } }
            \\#[inline(never)] extern "C" fn from_ffi(s: *const dyn Sub) -> i32 {
            \\    let sup: &dyn Super = unsafe { &*s };
            \\    sup.base()
            \\}
            \\pub fn run(_: i32) -> i32 { let v = Impl; from_ffi(&v as *const dyn Sub) }
        , &product);
        try t.expectEqual(@as(usize, 1), product.module.devirt.sites.len);
        try t.expectEqual(ssa.Devirt.OpenReason.foreign_edge, product.module.devirt.sites[0].open);
    }
}

test "rust.devirt track_caller method behind non-track_caller trait stays virtual naming the rule" {
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var product: mono.Product = .{
        .roots = &.{.{ .name = "run", .signature = .{ .uniform = .{ .scalar = .i32, .arity = 1 } } }},
    };
    try compileSingle(a,
        \\#[lang="panic_location"] struct Location<'a> { filename: &'a str, line: u32, col: u32 }
        \\trait Get { fn get(&self) -> i32; }
        \\struct Tracked;
        \\impl Get for Tracked {
        \\    #[track_caller]
        \\    fn get(&self) -> i32 { 88 }
        \\}
        \\#[inline(never)] fn call_get(g: &dyn Get) -> i32 { g.get() }
        \\pub fn run(_: i32) -> i32 { let x = Tracked; call_get(&x) }
    , &product);
    try t.expectEqual(@as(usize, 1), product.module.devirt.sites.len);
    try t.expectEqual(@as(usize, 1), product.module.devirt.targets.len);
    try t.expectEqual(ssa.Devirt.OpenReason.track_caller, product.module.devirt.targets[0].refused);

    const caller = for (product.module.functions.items, 0..) |*f, idx| {
        if (countOp(f, .call_indirect) == 1) break idx;
    } else return error.MissingVirtualCall;
    const call_idx = mem.findScalar(ssa.Op, product.module.functions.items[caller].insts.items(.op), .call_indirect).?;
    const site_id = findSiteId(&product.module.functions.items[caller]).?;
    try t.expectEqual(
        devirt.Decision{ .kept = .track_caller },
        devirt.decide(&product.module, product.module.functions.items, caller, call_idx, site_id),
    );
    _ = try opt.optimizeModule(a, &product.module);
    try t.expectEqual(@as(usize, 1), countOp(&product.module.functions.items[caller], .call_indirect));
}

test "rust.devirt absent object is read as absent and stays virtual" {
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var product: mono.Product = .{
        .roots = &.{.{ .name = "run", .signature = .{ .uniform = .{ .scalar = .i32, .arity = 1 } } }},
    };
    try compileSingle(a,
        \\trait Ghost { fn boo(&self) -> i32; }
        \\#[inline(never)] fn call_ghost(g: &dyn Ghost) -> i32 { g.boo() }
        \\pub fn run(x: i32) -> i32 {
        \\    if x == 123456 {
        \\        let f: fn(&dyn Ghost) -> i32 = call_ghost;
        \\        let _ = f;
        \\    }
        \\    x
        \\}
    , &product);
    try t.expectEqual(@as(usize, 1), product.module.devirt.sites.len);
    try t.expect(product.module.devirt.sites[0].closed);
    try t.expectEqual(@as(u32, 0), product.module.devirt.sites[0].concrete_count);
    const caller = for (product.module.functions.items, 0..) |*f, idx| {
        if (countOp(f, .call_indirect) == 1) break idx;
    } else return error.MissingVirtualCall;
    const call_idx = mem.findScalar(ssa.Op, product.module.functions.items[caller].insts.items(.op), .call_indirect).?;
    const site_id = findSiteId(&product.module.functions.items[caller]).?;
    try t.expectEqual(
        devirt.Decision{ .kept = .absent },
        devirt.decide(&product.module, product.module.functions.items, caller, call_idx, site_id),
    );
}

test "rust.devirt specialization target stays virtual naming specialization" {
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var product: mono.Product = .{
        .roots = &.{.{ .name = "run", .signature = .{ .uniform = .{ .scalar = .i32, .arity = 1 } } }},
    };
    try compileSingle(a,
        \\trait Spec { fn val(&self) -> i32; }
        \\impl<T> Spec for T { default fn val(&self) -> i32 { 5 } }
        \\struct S;
        \\#[inline(never)] fn call_spec(s: &dyn Spec) -> i32 { s.val() }
        \\pub fn run(_: i32) -> i32 { let s = S; call_spec(&s) }
    , &product);
    try t.expectEqual(@as(usize, 1), product.module.devirt.sites.len);
    try t.expectEqual(@as(usize, 1), product.module.devirt.targets.len);
    try t.expectEqual(ssa.Devirt.OpenReason.specialization, product.module.devirt.targets[0].refused);
    const caller = for (product.module.functions.items, 0..) |*f, idx| {
        if (countOp(f, .call_indirect) == 1) break idx;
    } else return error.MissingVirtualCall;
    const call_idx = mem.findScalar(ssa.Op, product.module.functions.items[caller].insts.items(.op), .call_indirect).?;
    const site_id = findSiteId(&product.module.functions.items[caller]).?;
    try t.expectEqual(
        devirt.Decision{ .kept = .specialization },
        devirt.decide(&product.module, product.module.functions.items, caller, call_idx, site_id),
    );
}

test "rust.devirt crate visibility keeps unseen crate target virtual and inlined library wrapper devirtualizes" {
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    // Library base crate (models `core`/`alloc` layer with a `Box`-like inline wrapper).
    var lib_front: session.Session = try .init(a, &.{});
    var lib_none: mono.Product = .{};
    const lib_src = try mem.concat(a, u8, &.{
        lib_prelude,
        \\pub trait FnLike { fn call_it(&self, x: i32) -> i32; }
        \\#[inline(always)]
        \\pub fn invoke_wrapper(f: &dyn FnLike, x: i32) -> i32 { f.call_it(x) }
        \\
    });
    const lib_crate = try compile.add(&lib_front, lib_src, &lib_none, .rust2024, &.{});
    var lib_db = try lib_front.queries(1);
    defer bodies.stored.dismiss(&lib_db);
    {
        var q = lib_db.worker(a, 0);
        q.query_scratch = t.allocator;
        defer bodies.stored.release(&q);
        try q.buildIndex();
    }

    // Program session above `lib_db`: `mid` (does not depend on `app`) + `app` (depends on `mid`).
    var front: session.Session = try .init(a, &.{lib_crate});
    front.base = &lib_db;
    var mid_none: mono.Product = .{};
    const mid_crate = try compile.add(
        &front,
        \\#![feature(no_core)] #![no_core] use entry::*;
        \\pub trait Speak { fn speak(&self) -> i32; }
        \\#[inline(never)] pub fn speak_in_mid(s: &dyn Speak) -> i32 { s.speak() }
    ,
        &mid_none,
        .rust2024,
        &.{.{ .name = "entry", .crate = lib_crate }},
    );
    var product: mono.Product = .{
        .compare = true,
        .roots = &.{.{ .name = "run", .signature = .{ .uniform = .{ .scalar = .i32, .arity = 1 } } }},
    };
    const app_crate = try compile.add(
        &front,
        \\#![feature(no_core)] #![no_core] #![no_main]
        \\use entry::*; use mid::*;
        \\struct Dog;
        \\impl Speak for Dog { fn speak(&self) -> i32 { 33 } }
        \\struct Mul3;
        \\impl FnLike for Mul3 { fn call_it(&self, x: i32) -> i32 { x * 3 } }
        \\#[inline(never)] fn speak_in_app(s: &dyn Speak) -> i32 { s.speak() }
        \\#[inline(never)] fn hot_loop(f: &dyn FnLike, n: i32) -> i32 {
        \\    let mut acc = 0;
        \\    let mut i = 0;
        \\    while i < n { acc = acc + invoke_wrapper(f, i); i = i + 1; }
        \\    acc
        \\}
        \\pub fn run(n: i32) -> i32 {
        \\    let d = Dog;
        \\    let m = Mul3;
        \\    speak_in_mid(&d) + speak_in_app(&d) + hot_loop(&m, n)
        \\}
    ,
        &product,
        .rust2024,
        &.{
            .{ .name = "entry", .crate = lib_crate },
            .{ .name = "mid", .crate = mid_crate },
        },
    );
    var db = try front.queries(1);
    defer bodies.stored.dismiss(&db);
    try mono.fromDatabase(a, &db, app_crate, null, &product, null);

    const mid_fn = findFnByName(&db, &product, "speak_in_mid").?;
    const app_fn = findFnByName(&db, &product, "speak_in_app").?;
    const wrap_fn = findFnByName(&db, &product, "invoke_wrapper").?;
    const loop_fn = findFnByName(&db, &product, "hot_loop").?;

    // Library body never takes the world; mid cannot see app's Dog; app sees Dog!
    try t.expect(!product.module.devirt.visibility.fn_takes_world[wrap_fn]);
    const mid_call = mem.findScalar(ssa.Op, product.module.functions.items[mid_fn].insts.items(.op), .call_indirect).?;
    const mid_site = findSiteId(&product.module.functions.items[mid_fn]).?;
    try t.expectEqual(
        devirt.Decision{ .kept = .unseen_target },
        devirt.decide(&product.module, product.module.functions.items, mid_fn, mid_call, mid_site),
    );
    const app_call = mem.findScalar(ssa.Op, product.module.functions.items[app_fn].insts.items(.op), .call_indirect).?;
    const app_site = findSiteId(&product.module.functions.items[app_fn]).?;
    try t.expect(devirt.decide(&product.module, product.module.functions.items, app_fn, app_call, app_site) == .direct);

    // Optimize: `mid::speak_in_mid` stays virtual, `app::speak_in_app` devirtualizes,
    // and `invoke_wrapper` inlines into `hot_loop` then devirtualizes + inlines `Mul3::call_it`!
    _ = try opt.optimizeModule(a, &product.module);
    try ssa.validateModule(a, &product.module);
    try t.expectEqual(@as(usize, 1), countOp(&product.module.functions.items[mid_fn], .call_indirect));
    try t.expectEqual(@as(usize, 0), countOp(&product.module.functions.items[app_fn], .call_indirect));
    try t.expectEqual(@as(usize, 0), countOp(&product.module.functions.items[loop_fn], .call_indirect));

    var code = try calling.publish(a, &product.module);
    defer code.deinit();
    const run = try code.getFn(*const fn (i32) callconv(.c) i32, 0);
    // 33 + 33 + 3*(0+1+2+3) = 66 + 18 = 84
    try t.expectEqual(@as(i32, 84), run(4));
}

threadlocal var inc_text: S = "";

fn readInc(_: A, _: S) !S {
    return inc_text;
}

test "rust.devirt determinism and incremental Kept cache invalidation when a new impl is added" {
    var pool = try work.WorkPool.init(t.allocator, t.io, 2);
    defer pool.deinit();

    const v1 = dyn_prelude ++
        \\trait Val { fn v(&self) -> i32; }
        \\struct One;
        \\impl Val for One { fn v(&self) -> i32 { 10 } }
        \\#[inline(never)] fn get(x: &dyn Val) -> i32 { x.v() }
        \\pub fn start(k: i32) -> i32 { let o = One; get(&o) + k }
    ;
    const v2 = dyn_prelude ++
        \\trait Val { fn v(&self) -> i32; }
        \\struct One; struct Two;
        \\impl Val for One { fn v(&self) -> i32 { 10 } }
        \\impl Val for Two { fn v(&self) -> i32 { 20 } }
        \\#[inline(never)] fn get(x: &dyn Val) -> i32 { x.v() }
        \\pub fn start(k: i32) -> i32 {
        \\    let o = One; let w = Two;
        \\    let r: &dyn Val = if k == 0 { &o } else { &w };
        \\    get(r)
        \\}
    ;

    const BuildResult = struct {
        bytes: S,
        world_digest: u64,
        concrete_count: u32,
        checked: []align(16) const u8,
        instances: []align(16) const u8,
        held: bool,
    };

    const runBuild = struct {
        fn go(
            a: A,
            wp: *work.WorkPool,
            src: S,
            prev_checked: []align(16) const u8,
            prev_instances: []align(16) const u8,
        ) !BuildResult {
            var local = heap.ArenaAllocator.init(t.allocator);
            defer local.deinit();
            const m = local.allocator();
            inc_text = src;
            var s: session.Session = try .init(m, &.{});
            const c = try s.add(.{
                .symbols = s.symbols,
                .id = @fromBackingInt(0),
                .name = "devirt_inc",
                .file = "devirt_inc.rs",
                .read = readInc,
                .edition = .rust2024,
            });
            var db = try s.queries(@intCast(wp.threadCount()));
            var past: reuse.Past = .{ .key = @splat(11), .bytes = prev_checked };
            const found = try check.program(
                m,
                t.allocator,
                &db,
                &.{.{ .crate = c, .known = false }},
                .{ .pool = wp },
                &past,
                .graph,
                null,
            );
            try t.expectEqual(0, found.status());
            const kept = try Kept.open(m, t.allocator, &db, &past, @splat(13), prev_instances, .{ .pool = wp });
            defer kept.close();
            const held = kept.proof != null;
            var product: mono.Product = .{
                .roots = &.{.{ .name = "start", .signature = .{ .uniform = .{ .scalar = .i32, .arity = 1 } } }},
                .kept = try kept.keeper(),
            };
            try mono.fromDatabase(m, &db, c, wp, &product, null);
            kept.watch(product.owners);
            _ = try kept.finish(m);
            const wd = product.module.devirt.world_digest;
            const cc = product.module.devirt.sites[0].concrete_count;
            _ = try opt.optimizeModule(m, &product.module);
            const compiled = try x86_64.compileModule(m, &product.module, .native);
            const next_checked = if (past.left) |x| blk: {
                const buf = try a.alignedAlloc(u8, .@"16", x.len);
                @memcpy(buf, x);
                break :blk buf;
            } else prev_checked;
            const next_instances = if (try kept.save(m)) |parts| blk: {
                var n: usize = 0;
                for (parts) |p| n += p.len;
                const buf = try a.alignedAlloc(u8, .@"16", n);
                var at: usize = 0;
                for (parts) |p| {
                    @memcpy(buf[at..][0..p.len], p);
                    at += p.len;
                }
                break :blk buf;
            } else prev_instances;
            return .{
                .bytes = try a.dupe(u8, compiled.bytes.items),
                .world_digest = wd,
                .concrete_count = cc,
                .checked = next_checked,
                .instances = next_instances,
                .held = held,
            };
        }
    }.go;

    var outer = heap.ArenaAllocator.init(t.allocator);
    defer outer.deinit();
    const a = outer.allocator();

    // Determinism: two fresh builds of v1 produce identical world_digest and identical machine-code bytes.
    const r1a = try runBuild(a, pool, v1, &.{}, &.{});
    const r1b = try runBuild(a, pool, v1, &.{}, &.{});
    try t.expectEqual(r1a.world_digest, r1b.world_digest);
    try t.expectEqual(@as(u32, 1), r1a.concrete_count);
    try t.expectEqualSlices(u8, r1a.bytes, r1b.bytes);

    // Warm incremental build of v1 reuses cache and produces identical bytes.
    const r1_warm = try runBuild(a, pool, v1, r1a.checked, r1a.instances);
    try t.expect(r1_warm.held);
    try t.expectEqual(r1a.world_digest, r1_warm.world_digest);
    try t.expectEqualSlices(u8, r1a.bytes, r1_warm.bytes);

    // Adding a second impl (`Two`) invalidates cache, updates world_digest + concrete_count, and matches fresh build!
    const r2_inc = try runBuild(a, pool, v2, r1a.checked, r1a.instances);
    const r2_fresh = try runBuild(a, pool, v2, &.{}, &.{});
    try t.expect(!r2_inc.held);
    try t.expect(r2_inc.world_digest != r1a.world_digest);
    try t.expectEqual(@as(u32, 2), r2_inc.concrete_count);
    try t.expectEqual(r2_fresh.world_digest, r2_inc.world_digest);
    try t.expectEqualSlices(u8, r2_fresh.bytes, r2_inc.bytes);
}

test "rust.devirt foreign static, non-generic enum edge, and method where clause with profile stay virtual" {
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    // 1. Foreign static carrying `*const dyn Trait` opens that trait with `.foreign_edge`.
    {
        var product: mono.Product = .{
            .roots = &.{.{ .name = "run", .signature = .{ .uniform = .{ .scalar = .i32, .arity = 1 } } }},
        };
        try compileSingle(a,
            \\trait Ext { fn f(&self) -> i32; }
            \\struct Local;
            \\impl Ext for Local { fn f(&self) -> i32 { 1 } }
            \\unsafe extern "C" { static EXT_OBJ: *const dyn Ext; }
            \\#[inline(never)] fn call_ext(e: &dyn Ext) -> i32 { e.f() }
            \\pub fn run(flag: i32) -> i32 {
            \\    if flag == 77 { unsafe { return (*EXT_OBJ).f(); } }
            \\    let l = Local;
            \\    call_ext(&l)
            \\}
        , &product);
        try t.expectEqual(@as(usize, 1), product.module.devirt.sites.len);
        try t.expectEqual(ssa.Devirt.OpenReason.foreign_edge, product.module.devirt.sites[0].open);
        try t.expect(!product.module.devirt.sites[0].closed);
    }

    // 2. Non-generic enum carrying `&'static dyn Trait` across `extern "C"` opens that trait with `.foreign_edge`.
    {
        var product: mono.Product = .{
            .roots = &.{.{ .name = "run", .signature = .{ .uniform = .{ .scalar = .i32, .arity = 1 } } }},
        };
        try compileSingle(a,
            \\trait Held { fn h(&self) -> i32; }
            \\struct One;
            \\impl Held for One { fn h(&self) -> i32 { 2 } }
            \\enum Boxed { None, Some(&'static dyn Held) }
            \\#[inline(never)] extern "C" fn from_c(b: Boxed) -> i32 {
            \\    match b { Boxed::None => 0, Boxed::Some(x) => x.h() }
            \\}
            \\static ONE: One = One;
            \\pub fn run(_: i32) -> i32 { from_c(Boxed::Some(&ONE)) }
        , &product);
        try t.expectEqual(@as(usize, 1), product.module.devirt.sites.len);
        try t.expectEqual(ssa.Devirt.OpenReason.foreign_edge, product.module.devirt.sites[0].open);
    }

    // 3. Method with its own where clause stays virtual even when its target carries a hot profile count,
    //    both in a closed program and in a library build (where `method_where_clause` beats `program_open`).
    for ([_]bool{ false, true }) |is_lib| {
        var product: mono.Product = .{
            .roots = &.{.{ .name = "run", .signature = .{ .uniform = .{ .scalar = .i32, .arity = 1 } } }},
            .library = is_lib,
        };
        try compileSingle(a,
            \\trait Tag {}
            \\impl Tag for i32 {}
            \\trait WithWhere { fn m(&self) -> i32 where i32: Tag; }
            \\struct S;
            \\impl WithWhere for S { fn m(&self) -> i32 where i32: Tag { 3 } }
            \\#[inline(never)] fn call_w(w: &dyn WithWhere) -> i32 { w.m() }
            \\pub fn run(_: i32) -> i32 { let s = S; call_w(&s) }
        , &product);
        try t.expectEqual(@as(usize, 1), product.module.devirt.sites.len);
        try t.expectEqual(ssa.Devirt.OpenReason.method_where_clause, product.module.devirt.sites[0].open);
        for (product.module.functions.items) |*f| f.profile_count = 1000;
        const caller = for (product.module.functions.items, 0..) |*f, idx| {
            if (countOp(f, .call_indirect) == 1) break idx;
        } else return error.MissingVirtualCall;
        const call_idx = mem.findScalar(
            ssa.Op,
            product.module.functions.items[caller].insts.items(.op),
            .call_indirect,
        ).?;
        const site_id = findSiteId(&product.module.functions.items[caller]).?;
        try t.expectEqual(
            devirt.Decision{ .kept = .method_where_clause },
            devirt.decide(&product.module, product.module.functions.items, caller, call_idx, site_id),
        );
    }
}

test "rust.devirt constant upcast survives cached Kept replay without dropping target" {
    const src = dyn_prelude ++
        \\trait Super { fn v(&self) -> i32; }
        \\trait Sub: Super {}
        \\struct SubVal;
        \\struct Other;
        \\impl Super for SubVal { fn v(&self) -> i32 { 10 } }
        \\impl Sub for SubVal {}
        \\impl Super for Other { fn v(&self) -> i32 { 20 } }
        \\const UP: &'static dyn Super = (&SubVal as &'static dyn Sub) as &'static dyn Super;
        \\#[inline(never)] fn call_s(s: &dyn Super) -> i32 { s.v() }
        \\pub fn start(flag: i32) -> i32 {
        \\    let o = Other;
        \\    let r: &dyn Super = if flag == 0 { UP } else { &o };
        \\    call_s(r)
        \\}
    ;

    const State = struct {
        var current: S = "";
    };
    State.current = src;
    const readConst = struct {
        fn read(alloc: A, path: S) anyerror!S {
            if (mem.eql(u8, path, "devirt_const_upcast.rs")) return try alloc.dupe(u8, State.current);
            return error.FileNotFound;
        }
    }.read;

    const pool = try work.WorkPool.init(t.allocator, t.io, 2);
    defer pool.deinit();

    const Run = struct {
        world_digest: u64,
        concrete_count: u32,
        checked: []align(16) const u8,
        instances: []align(16) const u8,
        held: bool,
    };

    const runBuild = struct {
        fn go(
            a: A,
            wp: *work.WorkPool,
            prev_checked: []align(16) const u8,
            prev_instances: []align(16) const u8,
        ) !Run {
            var arena = heap.ArenaAllocator.init(t.allocator);
            defer arena.deinit();
            const m = arena.allocator();
            var s = try session.Session.init(m, &.{});
            const c = try s.add(.{
                .symbols = s.symbols,
                .id = @fromBackingInt(0),
                .name = "devirt_const_upcast",
                .file = "devirt_const_upcast.rs",
                .read = readConst,
                .edition = .rust2024,
            });
            var db = try s.queries(@intCast(wp.threadCount()));
            var past: reuse.Past = .{ .key = @splat(21), .bytes = prev_checked };
            const found = try check.program(
                m,
                t.allocator,
                &db,
                &.{.{ .crate = c, .known = false }},
                .{ .pool = wp },
                &past,
                .graph,
                null,
            );
            try t.expectEqual(0, found.status());
            const kept = try Kept.open(m, t.allocator, &db, &past, @splat(23), prev_instances, .{ .pool = wp });
            defer kept.close();
            const held = kept.proof != null;
            var product: mono.Product = .{
                .roots = &.{.{ .name = "start", .signature = .{ .uniform = .{ .scalar = .i32, .arity = 1 } } }},
                .kept = try kept.keeper(),
            };
            try mono.fromDatabase(m, &db, c, wp, &product, null);
            kept.watch(product.owners);
            _ = try kept.finish(m);
            const wd = product.module.devirt.world_digest;
            const cc = product.module.devirt.sites[0].concrete_count;
            const next_checked = if (past.left) |x| blk: {
                const buf = try a.alignedAlloc(u8, .@"16", x.len);
                @memcpy(buf, x);
                break :blk buf;
            } else prev_checked;
            const next_instances = if (try kept.save(m)) |parts| blk: {
                var n: usize = 0;
                for (parts) |p| n += p.len;
                const buf = try a.alignedAlloc(u8, .@"16", n);
                var at: usize = 0;
                for (parts) |p| {
                    @memcpy(buf[at..][0..p.len], p);
                    at += p.len;
                }
                break :blk buf;
            } else prev_instances;
            return .{
                .world_digest = wd,
                .concrete_count = cc,
                .checked = next_checked,
                .instances = next_instances,
                .held = held,
            };
        }
    }.go;

    var outer = heap.ArenaAllocator.init(t.allocator);
    defer outer.deinit();
    const a = outer.allocator();

    const cold = try runBuild(a, pool, &.{}, &.{});
    try t.expect(!cold.held);
    try t.expectEqual(@as(u32, 2), cold.concrete_count);

    const warm = try runBuild(a, pool, cold.checked, cold.instances);
    try t.expect(warm.held);
    try t.expectEqual(@as(u32, 2), warm.concrete_count);
    try t.expectEqual(cold.world_digest, warm.world_digest);
}

test "rust.devirt opt-1 and native-1 caches rekey cleanly when a second impl is added" {
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const home = try tmp.dir.realPathFileAlloc(t.io, ".", a);

    const v1 =
        \\trait Val { fn v(&self) -> i32; }
        \\struct One;
        \\impl Val for One { fn v(&self) -> i32 { 10 } }
        \\#[inline(never)] fn helper(x: i32) -> i32 { x + 1 }
        \\#[inline(never)] fn dispatch(x: &dyn Val, k: i32) -> i32 { x.v() + helper(k) }
        \\pub fn run(k: i32) -> i32 { let o = One; dispatch(&o, k) }
    ;
    const v2 =
        \\trait Val { fn v(&self) -> i32; }
        \\struct One; struct Two;
        \\impl Val for One { fn v(&self) -> i32 { 10 } }
        \\impl Val for Two { fn v(&self) -> i32 { 20 } }
        \\#[inline(never)] fn helper(x: i32) -> i32 { x + 1 }
        \\#[inline(never)] fn dispatch(x: &dyn Val, k: i32) -> i32 { x.v() + helper(k) }
        \\pub fn run(k: i32) -> i32 {
        \\    let o = One; let w = Two;
        \\    let r: &dyn Val = if k == 0 { &o } else { &w };
        \\    dispatch(r, k)
        \\}
    ;

    var p1: mono.Product = .{
        .roots = &.{.{ .name = "run", .signature = .{ .uniform = .{ .scalar = .i32, .arity = 1 } } }},
    };
    try compileSingle(a, v1, &p1);
    p1.module.entries = &.{0};

    var p1_warm: mono.Product = .{
        .roots = &.{.{ .name = "run", .signature = .{ .uniform = .{ .scalar = .i32, .arity = 1 } } }},
    };
    try compileSingle(a, v1, &p1_warm);
    p1_warm.module.entries = &.{0};

    var p2_cached: mono.Product = .{
        .roots = &.{.{ .name = "run", .signature = .{ .uniform = .{ .scalar = .i32, .arity = 1 } } }},
    };
    try compileSingle(a, v2, &p2_cached);
    p2_cached.module.entries = &.{0};

    var p2_fresh: mono.Product = .{
        .roots = &.{.{ .name = "run", .signature = .{ .uniform = .{ .scalar = .i32, .arity = 1 } } }},
    };
    try compileSingle(a, v2, &p2_fresh);
    p2_fresh.module.entries = &.{0};

    const opts: @import("../../codegen/pack.zig").Options = .{ .goal = .speed, .name = "devirt_pack_test" };
    // Verify `opt-1` cache directly: cold misses, warm hits, and v2 rekeys `dispatch` while keeping `helper`.
    const optimized = @import("../../codegen/optimized.zig");
    {
        const opt_opts: @import("../../codegen/pack.zig").Options = .{ .goal = .speed, .name = "devirt_opt_test" };
        var p1_opt: mono.Product = .{
            .roots = &.{.{ .name = "run", .signature = .{ .uniform = .{ .scalar = .i32, .arity = 1 } } }},
        };
        try compileSingle(a, v1, &p1_opt);
        p1_opt.module.entries = &.{0};

        var opt_s1: optimized.Session = .{
            .home = home,
            .io = t.io,
            .options = opt_opts,
            .target = "x86_64-linux",
            .cpu = .{},
        };
        defer opt_s1.deinit();
        _ = try opt.optimizeModuleWithOptions(a, &p1_opt.module, .{ .kept = opt_s1.kept() });
        try opt_s1.finish();
        try t.expectEqual(@as(usize, 0), opt_s1.hits);

        var p1_opt_warm: mono.Product = .{
            .roots = &.{.{ .name = "run", .signature = .{ .uniform = .{ .scalar = .i32, .arity = 1 } } }},
        };
        try compileSingle(a, v1, &p1_opt_warm);
        p1_opt_warm.module.entries = &.{0};

        var opt_s1_warm: optimized.Session = .{
            .home = home,
            .io = t.io,
            .options = opt_opts,
            .target = "x86_64-linux",
            .cpu = .{},
        };
        defer opt_s1_warm.deinit();
        _ = try opt.optimizeModuleWithOptions(a, &p1_opt_warm.module, .{ .kept = opt_s1_warm.kept() });
        try t.expect(opt_s1_warm.hits > 0);

        var p2_opt: mono.Product = .{
            .roots = &.{.{ .name = "run", .signature = .{ .uniform = .{ .scalar = .i32, .arity = 1 } } }},
        };
        try compileSingle(a, v2, &p2_opt);
        p2_opt.module.entries = &.{0};

        var opt_s2: optimized.Session = .{
            .home = home,
            .io = t.io,
            .options = opt_opts,
            .target = "x86_64-linux",
            .cpu = .{},
        };
        defer opt_s2.deinit();
        _ = try opt.optimizeModuleWithOptions(a, &p2_opt.module, .{ .kept = opt_s2.kept() });
        try opt_s2.finish();
        // Unchanged `helper` hits `opt-1`, while rekeyed `dispatch` and `run` miss.
        try t.expect(opt_s2.hits > 0);
        try t.expect(opt_s2.made > 0);
    }

    var hits1: usize = 0;
    _ = try native.measured(a, t.io, home, .x86_64_linux, &p1.module, &hits1, opts, null);
    try t.expectEqual(@as(usize, 0), hits1);

    var hits1_warm: usize = 0;
    _ = try native.measured(a, t.io, home, .x86_64_linux, &p1_warm.module, &hits1_warm, opts, null);
    try t.expect(hits1_warm > 0);

    var hits2: usize = 0;
    const img_cached = try native.measured(a, t.io, home, .x86_64_linux, &p2_cached.module, &hits2, opts, null);
    try t.expect(hits2 < p2_cached.module.functions.items.len);
    const img_fresh = try native.emit(a, .x86_64_linux, &p2_fresh.module, .speed);
    try t.expectEqualSlices(u8, img_fresh.x86_64_linux.bytes.items, img_cached.x86_64_linux.bytes.items);
}

test "rust.devirt cached const fn upcast survives removing first constant consumer in Kept replay" {
    const v1 = dyn_prelude ++
        \\trait Super { fn v(&self) -> i32; }
        \\trait Sub: Super {}
        \\struct SubVal;
        \\struct Other;
        \\impl Super for SubVal { fn v(&self) -> i32 { 10 } }
        \\impl Sub for SubVal {}
        \\impl Super for Other { fn v(&self) -> i32 { 20 } }
        \\const fn make_up() -> &'static dyn Super { (&SubVal as &'static dyn Sub) as &'static dyn Super }
        \\const C1: &'static dyn Super = make_up();
        \\const C2: &'static dyn Super = make_up();
        \\#[inline(never)] fn call_s(s: &dyn Super) -> i32 { s.v() }
        \\#[inline(never)] fn use_c1() -> i32 { call_s(C1) }
        \\#[inline(never)] fn use_c2(flag: i32) -> i32 {
        \\    let o = Other;
        \\    let r: &dyn Super = if flag == 0 { C2 } else { &o };
        \\    call_s(r)
        \\}
        \\pub fn start(flag: i32) -> i32 { use_c1() + use_c2(flag) }
    ;
    const v2 = dyn_prelude ++
        \\trait Super { fn v(&self) -> i32; }
        \\trait Sub: Super {}
        \\struct SubVal;
        \\struct Other;
        \\impl Super for SubVal { fn v(&self) -> i32 { 10 } }
        \\impl Sub for SubVal {}
        \\impl Super for Other { fn v(&self) -> i32 { 20 } }
        \\const fn make_up() -> &'static dyn Super { (&SubVal as &'static dyn Sub) as &'static dyn Super }
        \\const C2: &'static dyn Super = make_up();
        \\#[inline(never)] fn call_s(s: &dyn Super) -> i32 { s.v() }
        \\#[inline(never)] fn use_c2(flag: i32) -> i32 {
        \\    let o = Other;
        \\    let r: &dyn Super = if flag == 0 { C2 } else { &o };
        \\    call_s(r)
        \\}
        \\pub fn start(flag: i32) -> i32 { use_c2(flag) }
    ;

    const State = struct {
        var current: S = "";
    };
    const readSrc = struct {
        fn read(alloc: A, path: S) anyerror!S {
            if (mem.eql(u8, path, "devirt_const_fn.rs")) return try alloc.dupe(u8, State.current);
            return error.FileNotFound;
        }
    }.read;

    const pool = try work.WorkPool.init(t.allocator, t.io, 2);
    defer pool.deinit();

    const Run = struct {
        concrete_count: u32,
        checked: []align(16) const u8,
        instances: []align(16) const u8,
    };

    const runBuild = struct {
        fn go(
            a: A,
            wp: *work.WorkPool,
            src: S,
            prev_checked: []align(16) const u8,
            prev_instances: []align(16) const u8,
        ) !Run {
            State.current = src;
            var arena = heap.ArenaAllocator.init(t.allocator);
            defer arena.deinit();
            const m = arena.allocator();
            var s = try session.Session.init(m, &.{});
            const c = try s.add(.{
                .symbols = s.symbols,
                .id = @fromBackingInt(0),
                .name = "devirt_const_fn",
                .file = "devirt_const_fn.rs",
                .read = readSrc,
                .edition = .rust2024,
            });
            var db = try s.queries(@intCast(wp.threadCount()));
            var past: reuse.Past = .{ .key = @splat(31), .bytes = prev_checked };
            const found = try check.program(
                m,
                t.allocator,
                &db,
                &.{.{ .crate = c, .known = false }},
                .{ .pool = wp },
                &past,
                .graph,
                null,
            );
            try t.expectEqual(0, found.status());
            const kept = try Kept.open(m, t.allocator, &db, &past, @splat(33), prev_instances, .{ .pool = wp });
            defer kept.close();
            var product: mono.Product = .{
                .roots = &.{.{ .name = "start", .signature = .{ .uniform = .{ .scalar = .i32, .arity = 1 } } }},
                .kept = try kept.keeper(),
            };
            try mono.fromDatabase(m, &db, c, wp, &product, null);
            kept.watch(product.owners);
            _ = try kept.finish(m);
            const cc = product.module.devirt.sites[0].concrete_count;
            const next_checked = if (past.left) |x| blk: {
                const buf = try a.alignedAlloc(u8, .@"16", x.len);
                @memcpy(buf, x);
                break :blk buf;
            } else prev_checked;
            const next_instances = if (try kept.save(m)) |parts| blk: {
                var n: usize = 0;
                for (parts) |p| n += p.len;
                const buf = try a.alignedAlloc(u8, .@"16", n);
                var at: usize = 0;
                for (parts) |p| {
                    @memcpy(buf[at..][0..p.len], p);
                    at += p.len;
                }
                break :blk buf;
            } else prev_instances;
            return .{ .concrete_count = cc, .checked = next_checked, .instances = next_instances };
        }
    }.go;

    var outer = heap.ArenaAllocator.init(t.allocator);
    defer outer.deinit();
    const a = outer.allocator();

    const r1 = try runBuild(a, pool, v1, &.{}, &.{});
    try t.expectEqual(@as(u32, 2), r1.concrete_count);

    // Removing C1 and its consumer while retaining C2 via Kept must still keep both Super targets.
    const r2 = try runBuild(a, pool, v2, r1.checked, r1.instances);
    try t.expectEqual(@as(u32, 2), r2.concrete_count);
}

test "rust.devirt foreign projection opens inner trait, build/size keep input immutable, and validation catches bad devirt" {
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    // 1. Foreign `dyn Factory<Output = &'static dyn Inner>` opens both `Factory` and `Inner`.
    {
        var product: mono.Product = .{
            .roots = &.{.{ .name = "run", .signature = .{ .uniform = .{ .scalar = .i32, .arity = 1 } } }},
        };
        try compileSingle(a,
            \\trait Inner { fn get(&self) -> i32; }
            \\trait Factory { type Output; fn make(&self) -> Self::Output; }
            \\struct One;
            \\impl Inner for One { fn get(&self) -> i32 { 7 } }
            \\struct F;
            \\impl Factory for F { type Output = &'static dyn Inner; fn make(&self) -> &'static dyn Inner { &ONE } }
            \\static ONE: One = One;
            \\static FAC: F = F;
            \\#[inline(never)] extern "C" fn from_c(f: &'static dyn Factory<Output = &'static dyn Inner>) -> i32 {
            \\    f.make().get()
            \\}
            \\pub fn run(_: i32) -> i32 { from_c(&FAC) }
        , &product);
        try t.expectEqual(@as(usize, 2), product.module.devirt.sites.len);
        for (product.module.devirt.sites) |site| {
            try t.expectEqual(ssa.Devirt.OpenReason.foreign_edge, site.open);
        }
    }

    // 2. Running `.build` and `.size` on a module must NOT strip `load32.aux` tags from borrowed `input`.
    {
        const src =
            \\trait Step { fn go(&self, x: i32) -> i32; }
            \\struct Add(i32);
            \\impl Step for Add { fn go(&self, x: i32) -> i32 { x + self.0 } }
            \\#[inline(never)] fn dispatch(s: &dyn Step, x: i32) -> i32 { s.go(x) }
            \\pub fn run(x: i32) -> i32 { let a = Add(5); dispatch(&a, x) }
        ;
        var p_shared: mono.Product = .{
            .roots = &.{.{ .name = "run", .signature = .{ .uniform = .{ .scalar = .i32, .arity = 1 } } }},
        };
        try compileSingle(a, src, &p_shared);
        p_shared.module.entries = &.{0};

        var p_fresh: mono.Product = .{
            .roots = &.{.{ .name = "run", .signature = .{ .uniform = .{ .scalar = .i32, .arity = 1 } } }},
        };
        try compileSingle(a, src, &p_fresh);
        p_fresh.module.entries = &.{0};

        _ = try native.emit(a, .x86_64_linux, &p_shared.module, .build);
        _ = try native.emit(a, .x86_64_linux, &p_shared.module, .size);
        const speed_after_other = try native.emit(a, .x86_64_linux, &p_shared.module, .speed);
        const speed_fresh = try native.emit(a, .x86_64_linux, &p_fresh.module, .speed);
        try t.expectEqualSlices(u8, speed_fresh.x86_64_linux.bytes.items, speed_after_other.x86_64_linux.bytes.items);
    }

    // 3. Conflicting world check refuses differing site rows with the same `world_digest`.
    {
        const s1 = [_]ssa.Devirt.Site{.{ .slot = 0, .slot_offset = 12, .principal_digest = 1, .digest = 100 }};
        const s2 = [_]ssa.Devirt.Site{.{ .slot = 0, .slot_offset = 12, .principal_digest = 1, .digest = 200 }};
        const w1: ssa.Devirt = .{ .world_digest = 0xdeadbeef, .sites = &s1 };
        const w2: ssa.Devirt = .{ .world_digest = 0xdeadbeef, .sites = &s2 };
        try t.expectError(error.ConflictingDevirtWorld, ssa.Devirt.checkConsistent(&w1, &w2));
    }

    // 4. `validateModule` rejects dangling `load32.aux` site tag when `devirt.sites` is empty.
    {
        var m: ssa.Module = .{};
        defer m.deinit(a);
        var b = try ssa.SsaBuilder.init(a, "dangling_tag", &.{.ptr}, .u32);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const p = try b.param(0);
        const v = try b.load32(p, 0);
        b.insts.items(.aux)[v] = 0;
        try b.ret(v);
        _ = try m.addFunction(a, try b.finish());
        try t.expectError(error.OperandOutOfBounds, ssa.validateModule(a, &m));
    }

    // 5. `validateModule` rejects zero-length target spans and `linked.isSystem` recognizes Windows system DLLs.
    {
        const linked = @import("../mono/linked.zig");
        try t.expect(linked.isSystem("kernel32.dll"));
        try t.expect(linked.isSystem("KERNEL32.DLL"));
        try t.expect(linked.isSystem("api-ms-win-core-synch-l1-2-0.dll"));
        try t.expect(!linked.isSystem("my_plugin.dll"));

        var m: ssa.Module = .{};
        defer m.deinit(a);
        var b = try ssa.SsaBuilder.init(a, "callee", &.{}, .void);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.ret(null);
        const fn0 = try m.addFunction(a, try b.finish());
        m.devirt = .{
            .targets = try a.dupe(ssa.Devirt.Target, &.{.{
                .vtable_offset = 0,
                .span_offset = 0,
                .span_len = 0,
                .callee = fn0,
                .type_digest = 1,
                .impl_crate = ssa.NONE,
            }}),
        };
        try t.expectError(error.OperandOutOfBounds, ssa.validateModule(a, &m));
    }
}
