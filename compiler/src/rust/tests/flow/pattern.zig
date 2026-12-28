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

// Also where an earlier iteration moved it.
test "rust.flow a value that may never have been set is unset, not moved" {
    try @import("../flow.zig").sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f<T>(){let a:T; loop {let _v=a;}}", 381 },
        .{ "fn f<T>(){let a:(T,T); loop {let _v=a.1;}}", 381 },
        .{ "fn f<T>(c:bool){let a:[T;2]; while c {let [_v,_]=a;}}", 381 },
        .{ "fn f<T>(c:bool,b:(T,T)){let a:(T,T); if c {a=b;} while c {let _v=a.1;} let _w=a.1;}", 381 },
        .{ "fn f<T>(c:bool,b:(T,T)){let a:(T,T); if c {a=b; let _v=a.1;} loop {let _w=a.1;}}", 382 },
        .{ "fn f<T>(c:bool,b:((T,T),T)){let a:((T,T),T); if c {a=b; let _v=a.0.0;} loop {let _w=a.0;}}", 381 },
        // A write into a part of what was never set puts that part back.
        .{
            "fn f<T>(c:bool,t:fn()->T,g:fn(T)){let mut a:(T,T); loop {g(a.0); a.0=t(); if c {break;}} g(a.0);}",
            381,
        },
        .{ "fn f<T>(c:bool,t:fn()->T,g:fn(T)){let mut a:(T,T); if c {g(a.0); a.0=t();} g(a.0);}", 381 },
        // It asks about all that is around it.
        .{ "fn f<T>(c:bool,b:((T,T),T),t:T){let mut a:((T,T),T); if c {a=b; let _v=a.0;} a.0.0=t;}", 381 },
        .{ "fn f<T>(c:bool,b:([T;2],T),t:T){let mut a:([T;2],T); if c {a=b; let _v=a.0;} a.0[1]=t;}", 381 },
        .{ "fn f<T>(c:bool,b:((T,T),T),t:T){let mut a:((T,T),T)=b; if c {let _v=a.0;} a.0.0=t;}", 382 },
    });
}

// The length is known, so an element has one number, from whichever end a pattern counts it.
test "rust.flow a run of an array's elements moves and is borrowed apart from the others" {
    try @import("../flow.zig").sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f<T>(a:[T;3])->[T;2]{let [_x,y@..]=a; y}", 0 },
        .{ "fn f<T>(a:[T;3])->[T;2]{let [y@..,_]=a; y}", 0 },
        .{ "fn f<T>(a:[T;3])->([T;1],[T;2]){let [x@..,_,_]=a; let [_,y@..]=a; (x,y)}", 0 },
        .{ "fn f<T>(a:[T;3]){let [_x@..,_]=a; let [_,_y@..]=a;}", 382 },
        .{ "fn f<T>(a:[T;3])->[T;3]{let [_x,_y@..]=a; a}", 382 },
        .{ "fn f<T>(a:[T;3])->T{let [_,_y@..]=a; let [x,..]=a; x}", 0 },
        .{ "fn f<T>(a:[T;3])->T{let [_,_y@..]=a; let [..,x]=a; x}", 382 },
        .{ "fn f<T>(a:[T;3])->[T;3]{let [_,_y@..,_,_]=a; a}", 0 },
        // A run is borrowed where an element outside it has moved.
        .{ "fn f<T>(a:[T;3]){let [_x,_,_]=a; let [_,ref _y@..]=a;}", 0 },
        .{ "fn f<T>(a:[T;3]){let [_,_,_x]=a; let [_,ref _y@..]=a;}", 382 },
        .{ "fn f<T>(a:[(T,T);3]){let [(_x,_),_,_]=a; let [_,ref _y@..]=a;}", 0 },
        .{ "fn f<T>(a:[(T,T);3]){let [_,(_x,_),_]=a; let [_,ref _y@..]=a;}", 382 },
        .{ "fn f<T>(a:[T;514]){let [x,..]=a; let [_,ref y@..]=a;}", 0 },
        .{ "fn f<T>(a:[T;514]){let [..,x]=a; let [_,ref y@..]=a;}", 382 },
        .{ "fn f<'a>(a:[&'a u8;514]){let [_,ref xs@..]:[&'a u8;514]=a; let p=xs;}", 0 },
        .{ "fn f<'a>(mut a:[&'a mut u8;514]){let [_,ref mut xs@..]:[&'a mut u8;514]=a; let p=xs;}", 0 },
        .{ "fn f<'a>(a:[&'a u8;514]){let [_,xs@..]:[&'a u8;514]=a; let p=(xs,a);}", 0 },
        .{ "fn f<T>(a:[T;3])->[T;2]{let [ref _x,..]=a; let [_,y@..]=a; let _z=_x; y}", 0 },
        .{ "fn f<T>(a:[T;3])->[T;2]{let [_,ref _x,_]=a; let [_,y@..]=a; let _z=_x; y}", 505 },
        // Also a run of no elements reads the array around it, and moves out of it. It takes nothing.
        .{ "fn f<T>(a:[T;2])->[T;0]{let _b=a; let [y@..,_,_]=a; y}", 382 },
        .{ "fn f<T>(){let a:[T;2]; let [_y@..,_,_]=a;}", 381 },
        .{ "fn f<T>(a:[T;2])->(T,T,[T;0]){let [x,z]=a; let [_,y@..,_]=a; (x,z,y)}", 0 },
        .{ "fn f<T>(a:[T;2])->[T;2]{let [_y@..,_,_]=a; let [_,_,_z@..]=a; a}", 0 },
        .{ "fn f<T>(mut a:[T;2],t:T){let r=&mut a; let [_y@..,_,_]=a; r[0]=t;}", 505 },
        .{ "fn f<T>(a:&([T;2],i32))->[T;0]{let [y@..,_,_]=a.0; y}", 507 },
        .{ "fn f<T>(a:&([T;2],i32))->[T;1]{let [y@..,_]=a.0; y}", 507 },
        .{ "fn f<T>(a:&[[T;2];2],i:usize)->[T;0]{let [y@..,_,_]=a[i]; y}", 508 },
        .{
            "fn f(s:L){let L([_y@..,_,_])=s;} struct L([R;2]); struct R(i32); impl D for L{fn release(&mut self){}}",
            509,
        },
        .{ "fn f(){let [_,_,_y@..]=A;} struct R(i32); static A:[R;2]=[R(1),R(2)];", 507 },
        .{ "fn f<T>(a:[(T,T);2]){let [(_x,_),_]=a; let [_y@..,_]=a;}", 382 },
        .{ "fn f<T>(a:[(T,T);2]){let [(_x,_),_]=a; let [_,_y@..]=a;}", 0 },
        .{ "fn f<T>(a:[T;3]){let [_x,_,_]=a; let [_,ref _y@..,_]=a; let [_y@..,_]=a;}", 382 },
        .{ "fn f<T>(a:[[T;2];2]){let [[_x,_],_]=a; let [_,_y@..]=a; let [[_,_z@..],_]=a;}", 0 },
        .{ "fn f<T>(mut a:[T;3],t:T){let [_x,_y@..]=a; a[1]=t;}", 382 },
        .{ "fn f<T>(mut a:[T;3],b:[T;3])->[T;3]{let [_x,_y@..]=a; a=b; a}", 0 },
        .{ "fn f<T>(a:[T;3],c:bool)->[T;3]{if c {let [_,_y@..]=a;} a}", 382 },
        .{ "fn f<T>(a:[T;3],c:bool){let k:[T;3]; if c {k=a; let [_,z@..]=k;} let [x,..]=k;}", 381 },
        .{ "fn f<T>(a:[T;3],c:bool){let k:[T;3]; if c {k=a; let [_,z@..]=k;} let x=k;}", 381 },
        .{ "fn f<T>(mut a:[T;3],c:bool,f:fn()->[T;3]){while c {let [_,ref y@..]=a; let [_,z@..]=a; a=f();}}", 0 },
        // Both ends of one array.
        .{ "fn f(a:&mut [i32;4]){let [ref x,..]=*a; let [..,ref mut y]=*a; *y=*x;}", 0 },
        .{ "fn f(a:&mut [i32;4]){let [ref x,..]=*a; let [..,ref mut y,_,_,_]=*a; *y=*x;}", 502 },
        .{ "fn f(a:&mut [i32;4]){let [_,_,ref x@..]=*a; let [ref mut y@..,_,_]=*a; y[0]=x[0];}", 0 },
        .{ "fn f(a:&mut [i32;4]){let [_,_,ref x@..]=*a; let [ref mut y@..,_]=*a; y[0]=x[0];}", 502 },
        // Without a known length the two ends can be one element, but not in a pattern that has room for both.
        .{ "fn f(a:&mut [i32]){if let [ref x,..,ref mut y]=*a{*y=*x;}}", 0 },
        .{ "fn f(a:&mut [i32]){if let [ref x,..]=*a{if let [..,ref mut y]=*a{*y=*x;}}}", 502 },
    });
}

// `z` is the move that rustc names. Of parts beside each other it is the latest one, and it is a part before what lies
// within another.
test "rust.flow a value moved in part reports the move that rustc names" {
    const std = @import("std");
    const flow = @import("../flow.zig");
    for ([_][]const u8{
        "fn f<T>(a:(T,T)){let (x,_)=a; let (_,z)=a; let y=a;}",
        "fn f<T>(a:(T,T)){let (_,x)=a; let (z,_)=a; let y=&a;}",
        "fn f<T>(a:P<T>){let P{a:x,..}=a; let P{b:z,..}=a; let y=a;} struct P<T>{a:T,b:T}",
        "fn f<T>(a:(T,(T,T))){let (z,_)=a; let (_,(x,_))=a; let y=a;}",
        "fn f<T>(a:((T,T),(T,T))){let ((z,_),_)=a; let (_,(x,_))=a; let y=a;}",
        // An assignment gives a part its place in that order too, and its drop moves nothing.
        "fn f<T>(mut a:(T,T),t:T){a.0=t; let (_,z)=a; let (x,_)=a; let y=a;}",
        "fn f<T>(mut a:((T,T),T),t:T){let (z,_)=a; a.0.0=t;}",
        "fn f<T>(mut a:((T,T),T),t:T,c:bool){if c {let ((_,x),_)=a;} else {let (z,_)=a;} a.0.1=t;}",
        // A move of what is around the part counts, and one of an earlier iteration only if none comes before the loop.
        "fn f<T>(a:((T,T),T),c:bool){let ((z,_),_)=a; while c {let (x,_)=a;} let ((y,_),_)=a;}",
        "fn f<T>(a:((T,T),T),c:bool){if c {let (z,_)=a;} loop {let ((x,_),_)=a;}}",
        "fn f<T>(a:[T;3]){let [_,_,z]=a; let [x,_,_]=a; let [_,y@..]=a;}",
        "fn f<T>(a:[T;3]){let [_,_,x]=a; let [_,z,_]=a; let [_,ref y@..]=a;}",
        "fn f<T>(a:[T;4]){let [_,_,x,_]=a; let [_,z,_,_]=a; let [_,ref y@..]=a;}",
        "fn f<T>(a:[T;4]){let [_,_,x,_]=a; let [_,z,_,_]=a; let y=a;}",
        "fn f<T,U>(a:[(T,U);3]){let [_,_,(z,_)]=a; let [(_,x),_,_]=a; let [_,ref y@..]=a;}",
        "fn f<T>(a:[T;3]){let [_,z@..]=a; let y=a;}",
        "fn f<T>(a:[T;3]){let [_,z@..]=a; let [y@..,_]=a;}",
        "fn f<T>(a:[(T,T);514]){let [..,(z,_)]=a; let [_,ref y@..]=a;}",
        "fn f<T>(a:[T;3]){loop {let [_,ref y@..]=a; let [_,z@..]=a;}}",
        "fn f<T>(a:[T;3],c:bool){loop {let [_,_,ref r]=a; let [_,z@..]=a; if c {break;}}}",
        "fn f<T>(a:[T;3],c:bool){while c {let [_,z@..]=a;}}",
        "fn f<T>(a:[T;3],c:bool){loop {let [_,ref r@..]=a; if c {break;} let [_,_,z]=a;}}",
        "fn f<T>(a:[T;3],c:bool){let k:[T;3]; if c {k=a; let [_,z@..]=k;} let [..,x]=k;}",
        "fn f<T>(a:[(T,T);3],c:bool){let k:[(T,T);3]; if c {k=a; let [_,z@..]=k;} let [..,(x,_)]=k;}",
    }) |source| {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const text = try std.mem.concat(a, u8, &.{ source, flow.markers });
        const out = try (try flow.single(a, text)).out;
        try std.testing.expect(out == .fault and out.fault.code == .moved);
        const related = out.fault.related orelse return error.MissingLocation;
        const tokens = try @import("../../syntax/lexer.zig").lex(a, text);
        try std.testing.expectEqualStrings("z", tokens.slice(text, @backingInt(related.token)));
    }
}

// Element by element, moving most of a long array would cost as much code as naming each.
test "rust.flow a run of an array's elements moves as one value" {
    const std = @import("std");
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const flow = @import("../flow.zig");
    const lengths = [_][]const u8{ "3", "513" };
    var sizes: [lengths.len]struct { statements: usize, projections: usize } = undefined;
    for (lengths, &sizes) |len, *size| {
        const text = try std.mem.concat(a, u8, &.{ "fn f<T>(a:[T;", len, "]){let [_x,_y@..]=a;}", flow.markers });
        const out = try (try flow.single(a, text)).out;
        var runs: usize = 0;
        for (out.body.statements) |stmt| {
            if (stmt != .assign or stmt.assign.value != .use or stmt.assign.value.use != .move) continue;
            const path = out.body.projection(stmt.assign.value.use.move);
            runs += @intFromBool(path.len == 1 and path[0] == .subslice);
        }
        try std.testing.expectEqual(1, runs);
        size.* = .{ .statements = out.body.statements.len, .projections = out.body.projections.len };
    }
    try std.testing.expectEqual(sizes[0], sizes[1]);
    // More elements than a run may move are named as what stops them.
    const long = "fn f<T>(a:[T;514]){let [_x,_y@..]=a;}" ++ flow.markers;
    try std.testing.expectError(error.GapArrayDropLadder, (try flow.single(a, long)).out);
}
