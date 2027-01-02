//! zig build test -Doptimize=ReleaseFast -Dfilter=rust.flow.speed
const std = @import("std");
const rustc = @import("asked.zig");
const t = std.testing;
const ArrayList = std.ArrayList;
const debug = std.debug;
const heap = std.heap;
const mem = std.mem;
const g = graph;
const hir = @import("../body/hir.zig");
const typed = @import("../body/typed.zig");
const ty = @import("../types/ty.zig");
const flow = @import("../flow/mod.zig");
const eval = @import("../code/eval.zig").eval;
const Meter = @import("../../fast/meter.zig").Meter;
const A = std.mem.Allocator;
const graph = @import("../flow/graph.zig");
const Case = enum {
    add,
    branch,
    labelled,
    binding,
    uninitialized,
    immutable,
    moved,
    destructors,
    rescope,
    repeated,
    speed,
};
const Body = struct { h: hir.Body, types: typed.Typed };

fn origin(i: usize) hir.Origin {
    return .{
        .place = .{ .buffer = @fromBackingInt(0), .node = .none },
        .token = @fromBackingInt(@as(u32, @intCast(i))),
    };
}

fn fill(a: A, comptime T: type, n: usize, value: T) ![]T {
    const col = try a.alloc(T, n);
    @memset(col, value);
    return col;
}

const Fixture = struct {
    a: A,
    nodes: ArrayList(hir.Node) = .empty,
    expr_ty: ArrayList(ty.Ty) = .empty,
    stmts: ArrayList(hir.Stmt) = .empty,
    pats: ArrayList(hir.PatNode) = .empty,
    locals: ArrayList(hir.LocalInfo) = .empty,
    local_ty: ArrayList(ty.Ty) = .empty,
    params: ArrayList(hir.Pat) = .empty,

    fn expr(f: *Fixture, kind: ty.Ty, node: hir.Node) !hir.Expr {
        const id: hir.Expr = @fromBackingInt(@as(u32, @intCast(f.nodes.items.len)));
        try f.nodes.append(f.a, node);
        try f.expr_ty.append(f.a, kind);
        return id;
    }

    fn literal(f: *Fixture, n: u128) !hir.Expr {
        return f.expr(.i32, .{ .lit = .{ .int = .{ .value = n, .suffix = null } } });
    }

    fn read(f: *Fixture, l: hir.Local) !hir.Expr {
        return f.expr(f.local_ty.items[@backingInt(l)], .{ .local = l });
    }

    fn bind(f: *Fixture, kind: ty.Ty, mutable: bool, param: bool, init: ?hir.Expr) !hir.Local {
        const i: u32 = @intCast(f.locals.items.len);
        const l: hir.Local = @fromBackingInt(i);
        const p: hir.Pat = @fromBackingInt(i);
        try f.locals.append(f.a, .{
            .name = @fromBackingInt(i + 1),
            .origin = origin(i),
            .kind = if (param) .param else .binding,
        });
        try f.local_ty.append(f.a, kind);
        try f.pats.append(f.a, .{ .bind = .{ .local = l, .mode = .{ .is_mut = mutable }, .sub = .none } });
        if (param) {
            try f.params.append(f.a, p);
        } else {
            try f.stmts.append(f.a, .{ .let = .{
                .pat = p,
                .ty = .none,
                .init = if (init) |e| .of(e) else .none,
                .else_ = .none,
            } });
        }
        return l;
    }

    fn assign(f: *Fixture, x: hir.Local) !void {
        const e = try f.expr(.unit, .{ .assign = .{ .lhs = try f.read(x), .rhs = try f.literal(7) } });
        try f.stmts.append(f.a, .{ .expr = .{ .value = e, .semi = true } });
    }

    fn tail(f: *Fixture, ts: ty.Types, case: Case, count: usize) !hir.Expr {
        switch (case) {
            .add => return f.expr(.i32, .{ .binary = .{
                .op = .add,
                .lhs = try f.literal(4),
                .rhs = try f.literal(3),
            } }),
            .branch => return f.expr(.i32, .{ .if_ = .{
                .cond = try f.expr(.bool, .{ .lit = .{ .bool = false } }),
                .then = try f.literal(1),
                .else_ = .of(try f.literal(2)),
            } }),
            .labelled => {
                const value = try f.literal(7);
                const exit = try f.expr(.prim(.never), .{ .break_ = .{
                    .label = @fromBackingInt(2),
                    .value = .of(value),
                } });
                return f.expr(.i32, .{ .block = .{
                    .stmts = .{},
                    .tail = .of(exit),
                    .is_unsafe = false,
                    .labelled = true,
                } });
            },
            .moved => {
                const ref = try ts.make(.{ .ref = .{ .ty = .i32, .region = .re_erased, .mutability = .mut } });
                const x = try f.bind(ref, false, true, null);
                _ = try f.bind(ref, false, false, try f.read(x));
                _ = try f.bind(ref, false, false, try f.read(x));
                return f.literal(0);
            },
            .binding, .immutable, .uninitialized => {
                const x = try f.bind(.i32, false, false, if (case == .uninitialized) null else try f.literal(4));
                if (case == .immutable) try f.assign(x);
                return f.read(x);
            },
            .destructors => {
                const nominal = try ts.make(.{ .adt = .{ .def = .fromRaw(1), .args = .no_args } });
                _ = try f.bind(nominal, false, true, null);
                _ = try f.bind(nominal, false, true, null);
                const value = try f.bind(.i32, false, true, null);
                return f.expr(.i32, .{ .binary = .{ .op = .add, .lhs = try f.read(value), .rhs = try f.literal(2) } });
            },
            .rescope => {
                const nominal = try ts.make(.{ .adt = .{ .def = .fromRaw(1), .args = .no_args } });
                const arg = try f.bind(nominal, false, true, null);
                const temp = try f.expr(nominal, .{ .block = .{
                    .stmts = .{},
                    .tail = .of(try f.read(arg)),
                    .is_unsafe = false,
                    .labelled = false,
                } });
                const field = try f.expr(.i32, .{ .field = .{ .value = temp, .name = .empty } });
                try f.pats.append(f.a, .{ .value = try f.literal(1) });
                const cond = try f.expr(.bool, .{ .let_ = .{ .pat = @fromBackingInt(1), .value = field } });
                return f.expr(.i32, .{ .if_ = .{
                    .cond = cond,
                    .then = try f.literal(1),
                    .else_ = .of(try f.literal(2)),
                } });
            },
            .repeated => {
                const len = try ts.make(.{ .ct_int = .{
                    .ty = .usize,
                    .w0 = @intCast(count),
                    .w1 = 0,
                    .w2 = 0,
                    .w3 = 0,
                } });
                const array = try ts.make(.{ .array = .{ .elem = .i32, .len = len } });
                _ = try f.bind(
                    array,
                    false,
                    false,
                    try f.expr(array, .{ .repeat = .{ .value = try f.literal(7), .len = .fromRaw(1) } }),
                );
                return f.literal(1);
            },
            .speed => {
                const x = try f.bind(.i32, true, false, try f.literal(4));
                for (0..count) |_| try f.assign(x);
                return f.read(x);
            },
        }
    }
};

fn fixture(a: A, ts: ty.Types, case: Case, count: usize) !Body {
    var f: Fixture = .{ .a = a };
    const tail = try f.tail(ts, case, count);
    const root = try f.expr(.i32, .{ .block = .{
        .stmts = .{ .len = @intCast(f.stmts.items.len) },
        .tail = .of(tail),
        .is_unsafe = false,
        .labelled = false,
    } });
    const n = f.nodes.items.len;
    const m = f.pats.items.len;
    const origins = try a.alloc(hir.Origin, n);
    const res = try fill(a, typed.Resolution, n, .builtin);
    for (f.nodes.items, origins, res, 0..) |node, *o, *r, i| {
        o.* = origin(i);
        if (node == .local) r.* = .{ .local = node.local };
        if (node == .field) r.* = .{ .field = 0 };
    }
    const pats = try a.alloc(hir.Origin, m);
    for (pats, 0..) |*o, i| o.* = origin(i);
    return .{
        .h = .{
            .owner = .fromRaw(0),
            .exprs = f.nodes.items,
            .expr_origins = origins,
            .pats = f.pats.items,
            .pat_origins = pats,
            .ty_nodes = &.{},
            .locals = f.locals.items,
            .arms = &.{},
            .stmts = f.stmts.items,
            .field_inits = &.{},
            .field_pats = &.{},
            .extra = &.{},
            .params = f.params.items,
            .value = root,
        },
        .types = .{
            .expr_ty = f.expr_ty.items,
            .adjust_at = try fill(a, u32, n + 1, 0),
            .adjusts = &.{},
            .resolution = res,
            .pat_ty = if (case == .rescope) try a.dupe(ty.Ty, &.{ f.local_ty.items[0], .i32 }) else f.local_ty.items,
            .pat_derefs = try fill(a, []const ty.Ty, m, &.{}),
            .pat_resolution = try fill(a, typed.Resolution, m, .builtin),
            .pat_mode = try fill(a, typed.BindingMode, m, .move),
            .ty_nodes = &.{},
            .local_ty = f.local_ty.items,
            .closures = &.{},
            .annotations = &.{},
            .faults = &.{},
        },
    };
}

fn types(a: A) !ty.Types {
    const global = try a.create(ty.Global);
    try global.init(a);
    const local = try a.create(ty.Types.Local);
    try local.init(a);
    return .{ .global = global, .local = local };
}

test "rust.flow typed bodies agree with rustc diagnostics and results" {
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const ts = try types(a);
    const cases = [_]struct { Case, []const u8, u16, u128 }{
        .{ .add, "fn f()->i32{4+3}", 0, 7 },
        .{ .branch, "fn f()->i32{if false {1}else{2}}", 0, 2 },
        .{ .labelled, "fn f()->i32{'done: {break 'done 7}}", 0, 7 },
        .{ .binding, "fn f()->i32{let x=4;x}", 0, 4 },
        .{ .uninitialized, "fn f()->i32{let x:i32;x}", 381, 0 },
        .{ .immutable, "fn f()->i32{let x=4;x=7;x}", 384, 0 },
        .{ .moved, "fn f(x:&mut i32)->i32{let a=x;let b=x;0}", 382, 0 },
    };
    for (cases) |case| {
        errdefer debug.print("source: {s}\n", .{case[1]});
        const b = try fixture(a, ts, case[0], 0);
        const out = try flow.run(a, ts, &b.h, &b.types, .i32, true);
        switch (out) {
            .body => |body| {
                try t.expectEqual(0, case[2]);
                try t.expectEqual(.lowered, body.phase);
                try t.expectEqual(case[3], try eval(a, ts, &body, &.{}));
            },
            .fault => |fault| {
                try t.expect(case[2] != 0);
                try t.expectEqual(case[2], @backingInt(fault.code));
            },
        }
    }
}

// The leading space keeps rows about fixture language items from the oracle.
test "rust.flow parameters copy through supertraits" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{ " fn f<T:N>(x:&T)->T {*x} trait N:C{}", 0 },
        .{
            " fn f(x:R)->i32 {0} struct R(P,Z); type P=u32 is 1..=9; struct Z; impl D for Z{fn release(&mut self){}}",
            0,
        },
        .{ " fn f<T:M>(x:T)->(T,T) {(x,x)} trait N:C{} trait M:N{}", 0 },
        .{ " fn f<T>(x:&T)->T where T:N {*x} trait N{}", 507 },
        .{ " trait N:C+S{fn f(&self)->Self{*self}}", 0 },
        .{ " trait N:S{fn f(&self)->Self{*self}}", 507 },
        .{ " fn f<T:N>(x:&T::V)->T::V {*x} trait N{type V:C;}", 0 },
        .{ " fn f<T:N>(x:&T::V)->T::V {*x} trait N{type V:M;} trait M:C{}", 0 },
        .{ " fn f<T:N<V=u8>>(x:&T::V)->u8 {*x} trait N{type V;}", 0 },
        .{ " fn f<T:N>(x:&R<T>)->R<T> {*x} trait N:C{} struct R<T>(T); impl<T:C> C for R<T>{}", 0 },
        .{ " fn f<T:N>(x:&O<T::V>)->O<T::V> {*x} trait N{type V:C;} enum O<T>{A(T),B} impl<T:C> C for O<T>{}", 0 },
        .{ " fn f<T:N>(x:&O<T::V>)->O<T::V> {*x} trait N{type V;} enum O<T>{A(T),B} impl<T:C> C for O<T>{}", 507 },
        .{ " fn f<T:N>(x:O<T::V>)->(O<T::V>,O<T::V>) {(x,x)} trait N{type V;} enum O<T>{A(T),B}", 382 },
        .{
            " fn f<T:N>(mut i:T)->i32 {match i.next() {O::A(_)=>1,O::B=>0}} trait N{type V; fn next(&mut self)->O<Self::V>;} enum O<T>{A(T),B}",
            0,
        },
        .{
            " trait N:S{type V; fn f(mut self)->O<Self::V>{let x=self.next(); x} fn next(&mut self)->O<Self::V>;} enum O<T>{A(T),B}",
            0,
        },
    });
}

// The hidden type does not count, not even where it is copyable.
test "rust.flow an opaque type moves unless its bounds copy it" {
    const tail =
        " fn g()->impl P {3} fn c()->impl P+C {3} trait P{} impl P for i32{} fn eat<T>(_:T){} struct W<T>(T,i32); struct K(R); struct R; impl D for R{fn release(&mut self){}}";
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f()->i32 {let x=g(); let y=x; 1}" ++ tail, 0 },
        .{ "fn f()->i32 {let x=g(); eat(x); eat(x); 1}" ++ tail, 382 },
        .{ "fn f()->i32 {let x=c(); eat(x); eat(x); 1}" ++ tail, 0 },
        .{ "fn f(b:bool)->i32 {let x=W(g(),1); if b {eat(x.0);} x.1}" ++ tail, 0 },
        .{ "fn f()->i32 {let x=W(g(),1); let y=x; x.1}" ++ tail, 382 },
        .{ "fn f()->i32 {let x=(c(),1); eat(x); eat(x.0); x.1}" ++ tail, 0 },
        .{ "fn f()->i32 {let mut x=g(); x=x; let y=[W(x,2)]; 1}" ++ tail, 0 },
        .{ "fn f()->impl P {let x=g(); let y=K(R); x}" ++ tail, 0 },
    });
}

test "rust.flow what a projection owns is what its value owns" {
    const tail = " trait P{type V;} fn eat<T>(_:T){}";
    try sources(false, [_]struct { []const u8, u16 }{
        // The projection asks whether `N` is sized, and `N` ends in the projection.
        .{
            "fn f(x:N)->i32 {let y=x; 1} struct N(i32,L<*mut N>); struct L<T:P>(J<T::V>); struct J<T:?S>(T); impl<T> P for *mut T{type V=J<*mut T>;}" ++ tail,
            0,
        },
        // Finding the value ignores lifetimes. That says nothing about copying it.
        .{
            "fn f<T:C>(x:<W<&T> as P>::V)->i32 {eat(x); eat(x); 1} struct W<T>(T); impl<'a,T:C> P for W<&'a T>{type V=T;}" ++ tail,
            0,
        },
        .{
            "fn f<T>(x:<W<&T> as P>::V)->i32 {eat(x); eat(x); 1} struct W<T>(T); impl<'a,T> P for W<&'a T>{type V=T;}" ++ tail,
            382,
        },
        .{
            "impl<T:F> Q<&T> for W<T>{type V=T; fn q(self,o:&T)->Self::V {self.0}} trait Q<R>{type V; fn q(self,o:R)->Self::V;} trait F:C{} struct W<T>(T); impl<T:C> C for W<T>{}" ++ tail,
            0,
        },
        // A projection that stays as it is compares no lifetimes, so a reference to it copies.
        .{
            "fn f<'a,M:D2>(x:W<&'a <M::S as Y<'a>>::O>)->i32 {eat(x); eat(x); 1} trait Y<'a>{type O;} trait D2{type S:for<'b> Y<'b>;} struct W<T>(T); impl<T:C> C for W<T>{}" ++ tail,
            0,
        },
        .{
            "fn f<'a,M:D2>(x:W<<M::S as Y<'a>>::O>)->i32 {eat(x); eat(x); 1} trait Y<'a>{type O;} trait D2{type S:for<'b> Y<'b>;} struct W<T>(T); impl<T:C> C for W<T>{}" ++ tail,
            382,
        },
    });
    // This one copies only for one lifetime.
    try sources(false, [_]struct { void, []const u8, u16 }{
        .{
            {},
            "fn f<'a,M:D2>(x:<M::S as Y<'a>>::O)->i32 where <M::S as Y<'static>>::O:C {eat(x); eat(x); 1} trait Y<'a>{type O;} trait D2{type S:for<'b> Y<'b>;}" ++ tail,
            1,
        },
    });
}

test "rust.flow a thread local static is reached through an address that the thread asks for" {
    const items =
        " #[thread_local] static T:W=W(4); #[thread_local] static mut M:W=W(5); static G:W=W(6); struct W(i32); impl W{fn get(&self)->i32{self.0}}" ++
        " #[lang=\"sized\"] trait S {} #[lang=\"copy\"] trait C {}";
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const symbols = try a.create(@import("../mod.zig").names.Symbols);
    try symbols.init(a);
    const ts = try types(a);
    // How often the address is asked for, and the fault. The last two let it out of the thread.
    for ([_]struct { []const u8, usize, u16 }{
        .{ "fn f()->i32 {T.0}", 1, 0 },
        .{ "fn f()->i32 {T.get()}", 1, 0 },
        .{ "fn f()->i32 {let r=&T; let W(ref n)=T; r.0+*n}", 2, 0 },
        .{ "fn f()->i32 {unsafe{M.0=7; let r=&mut M; r.0=8; M.0}}", 3, 0 },
        .{ "fn f()->*const W {&raw const T}", 1, 0 },
        .{ "fn f()->i32 {G.get()}", 0, 0 },
        .{ "fn f()->&'static W {&T}", 1, 712 },
        .{ "fn f()->&'static mut W {unsafe{&mut M}}", 1, 712 },
    }) |row| {
        const text = try mem.concat(a, u8, &.{ row[0], items });
        errdefer debug.print("source: {s}\n", .{row[0]});
        const b = (try (try loweredIn(.rust2024, .instance, a, ts, symbols, text)).out).body;
        var asked: usize = 0;
        for (b.statements) |stmt| {
            if (stmt == .assign and stmt.assign.value == .thread_local) {
                asked += 1;
            }
        }
        try t.expectEqual(row[1], asked);
        const checked = try (try lowered(a, ts, symbols, text)).out;
        if (row[2] == 0) try t.expect(checked == .body) else try t.expectEqual(row[2], @backingInt(checked.fault.code));
    }
}

test "rust.flow a scrutinee is a place that only a binding moves from" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f<T>(x:&O<T>)->bool {match *x {O::A(_)=>true,O::B=>false}} enum O<T>{A(T),B}", 0 },
        .{ "fn f<T>(x:&O<T>)->O<&T> {match *x {O::A(ref y)=>O::A(y),O::B=>O::B}} enum O<T>{A(T),B}", 0 },
        .{ "fn f<T>(x:&mut O<T>)->O<&mut T> {match *x {O::A(ref mut y)=>O::A(y),O::B=>O::B}} enum O<T>{A(T),B}", 0 },
        .{ "fn f<T>(x:&O<T>)->bool {if let O::A(_)=*x {true} else {false}} enum O<T>{A(T),B}", 0 },
        .{ "fn f<T>(x:&O<T>)->O<T> {match *x {O::A(y)=>O::A(y),O::B=>O::B}} enum O<T>{A(T),B}", 507 },
        .{ "fn f<T>(x:&(T,i32))->i32 {let (_,n)=*x; n}", 0 },
        .{ "fn f<T>(x:&(T,i32))->T {let (t,_)=*x; t}", 507 },
        .{ "fn f<T>(x:&[O<T>],i:usize)->bool {match x[i] {O::A(_)=>true,O::B=>false}} enum O<T>{A(T),B}", 0 },
        .{ "fn f(x:&[i32])->i32 {match *x {[a,..]=>a,_=>0}}", 0 },
        .{
            "fn f<T>(x:O<T>,n:i32)->i32 {match x {O::A(_) if n==1=>1,O::A(ref y) if n==2=>{y;2},_=>0}} enum O<T>{A(T),B}",
            0,
        },
        .{ "fn f<T>(x:T)->T {match x {y=>y}}", 0 },
    });
}

test "rust.flow a run of an array checks Clone on the part that moved" {
    const fields =
        \\fn f(move a: [(R,U);3]) {
        \\    let [_,_,(z,_)]=move a;
        \\    let [(_,x),_,_]=move a;
        \\    let [_,ref y@..]=move a;
        \\}
    ;
    const run = "fn f(move a:[R;3]){let [_,z@..]=move a; let [_,_,y]=move a;}";
    const items =
        \\type R(u32) type U(u8)
        \\#[lang="sized"] trait Sized{} #[lang="copy"] trait Copy{} #[lang="drop"] trait Drop{}
        \\#[lang="clone"] trait Clone{}
    ;
    for ([_]struct { []const u8, ?u64 }{
        .{ fields ++ items ++ " impl Clone for R{}", 4 },
        .{ fields ++ items ++ " impl Clone for U{}", null },
        .{ run ++ items ++ " impl Clone for [R;2]{}", 8 },
    }) |row| {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const symbols = try a.create(@import("../mod.zig").names.Symbols);
        try symbols.init(a);
        const out = try (try loweredIn(.blaze2027, .whole, a, try types(a), symbols, row[0])).out;
        try t.expect(out == .fault and out.fault.code == .moved);
        const related = out.fault.related orelse return error.MissingLocation;
        const tokens = try @import("../syntax/lexer.zig").lex(a, row[0]);
        try t.expectEqualStrings("z", tokens.slice(row[0], @backingInt(related.token)));
        const size = row[1] orelse {
            try t.expect(out.fault.copy == null);
            continue;
        };
        const copy = out.fault.copy orelse return error.MissingCopy;
        try t.expectEqual(related, copy.origin);
        try t.expectEqual(size, copy.size);
    }
}

test "rust.flow a value inside another moves out, and an assignment ends the old one" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f<T>(x:W<T>)->T {x.a} struct W<T>{a:T,b:i32}", 0 },
        .{ "fn f<T>(x:W<V<T>>)->(T,i32) {(x.a.0,x.b)} struct W<T>{a:T,b:i32} struct V<T>(T);", 0 },
        .{ "fn f<T>(x:W<T>)->T {x.a} struct W<T>{a:T} impl<T> D for W<T>{fn release(&mut self){}}", 509 },
        .{ "fn f<T>(x:W<T>)->(T,T) {(x.a,x.a)} struct W<T>{a:T}", 382 },
        .{ "fn f<T>(x:&mut T,y:T) {*x=y}", 0 },
        .{ "fn f<T>(x:&mut W<T>,y:T) {x.a=y} struct W<T>{a:T}", 0 },
        .{ "fn f<T>(x:&W<T>,y:T) {x.a=y} struct W<T>{a:T}", 594 },
        .{ "fn f<T>(x:&mut [T],y:T,i:usize) {x[i]=y}", 0 },
        .{ "fn f<T>(mut x:W<T>,y:T)->W<T> {x.a=y; x} struct W<T>{a:T}", 0 },
        .{ "fn f<T>(mut x:W<T>,y:T)->(T,W<T>) {let z=x.a; x.a=y; (z,x)} struct W<T>{a:T}", 0 },
        .{ "fn f<T>(mut x:W<T>,y:T)->W<T> {x.a=y; x} struct W<T>{a:T} impl<T> D for W<T>{fn release(&mut self){}}", 0 },
        .{ "fn f(mut x:W)->i32 {x.a=2; x.a} struct W{a:i32} impl D for W{fn release(&mut self){}}", 0 },
        .{ "fn f<T>(x:&mut T,y:T,z:T) {*x=y; *x=y;}", 382 },
        .{ "fn f<T>(x:&mut T,y:T)->&mut T {let r=&mut *x; *x=y; r}", 506 },
        .{ "fn f<T>(x:&mut W<T>,y:T)->(&T,i32) {x.a=y; (&x.a,x.b)} struct W<T>{a:T,b:i32}", 0 },
        .{ "fn f<T>(y:T) {let mut x:W<T>; x.a=y;} struct W<T>{a:T}", 381 },
    });
}

test "rust.flow alternatives, nested bindings and the rest of a slice bind" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f<T>(x:O<T>)->T {match x {O::A(y)|O::B(y)=>y}} enum O<T>{A(T),B(T)}", 0 },
        .{ "fn f<T>(x:O<T>)->T {let (O::A(y)|O::B(y))=x; y} enum O<T>{A(T),B(T)}", 0 },
        .{ "fn f<T>(x:O<T>)->(T,O<T>) {match x {O::A(y)|O::B(y)=>(y,x)}} enum O<T>{A(T),B(T)}", 382 },
        .{ "fn f<T>(x:&O<T>)->&T {match x {O::A(y)|O::B(y)=>y}} enum O<T>{A(T),B(T)}", 0 },
        .{ "fn f<T>(x:&mut O<T>,z:T) {match x {O::A(y)|O::B(y)=>*y=z}} enum O<T>{A(T),B(T)}", 0 },
        .{
            "fn f(x:(O<i32>,O<i32>))->i32 {match x {(O::A(a)|O::B(a),O::A(b)|O::B(b)) if a==1=>b,(O::A(a),_)=>a,_=>0}} enum O<T>{A(T),B(T)}",
            0,
        },
        .{
            "fn f<T>(x:&O<T>)->Option<&O<T>> {match x {y@O::A(_)=>Option::Some(y),_=>Option::None}} enum O<T>{A(T),B(T)} enum Option<T>{Some(T),None}",
            0,
        },
        .{ "fn f<T>(x:O<T>)->O<T> {match x {y@O::A(_)=>y,y=>y}} enum O<T>{A(T),B(T)}", 0 },
        .{ "fn f(x:i32)->i32 {match x {y@1..=5=>y,y@(-3|-1)=>y,_=>0}}", 0 },
        .{ "fn f(x:&[i32])->&[i32] {match x {[_,y@..]=>y,[]=>x}}", 0 },
        .{ "fn f(x:&[i32])->&[i32] {match x {[_,y@..,_]=>y,_=>x}}", 0 },
        .{ "fn f()->i32 {let (a,b); a=1; b=a; b}", 0 },
        .{ "fn f()->i32 {let (a,b):(i32,i32); a=1; b}", 381 },
    });
}

// The results are the ones of rustc.
test "rust.flow a pattern compares with a constant part by part" {
    const run = @import("programs.zig").expectSource;
    const items =
        " #[lang=\"copy\"] trait Copy{} impl Copy for E{} impl Copy for P{} #[lang=\"drop\"] trait Drop{fn drop(&mut self);} #[lang=\"drop_glue\"] fn drop_glue<T>(_: &mut T) {} #[lang=\"structural_peq\"] trait Same{} #[lang=\"eq\"] trait Equal<R:?Sized=Self>{fn eq(&self,o:&R)->bool;} " ++
        "impl Equal for str{fn eq(&self,o:&str)->bool{let a=unsafe{&*(self as *const str as *const [u8])}; let b=unsafe{&*(o as *const str as *const [u8])}; match (a,b){([],[])=>true,([x],[y])=>*x==*y,([x,v],[y,w])=>*x==*y&&*v==*w,_=>false}}} " ++
        "struct P{x:i8,y:(bool,f64)} impl Same for P{} enum E{F,G(u8,i32),H{a:&'static u8}} impl Same for E{} " ++
        "const P0:P=P{x:-3,y:(true,0.5)}; const E0:E=E::G(7,-9); const E1:E=E::H{a:&4}; const S:&[i16]=&[1,2]; const T:&str=\"ab\"; const Z:&u8=&3; const N:f32=-1.5; const A:[E;2]=[E::F,E::G(1,2)]; ";
    inline for (.{
        .{
            "fn g(x:P)->i32{match x{P0=>1,P{x:-3,..}=>2,_=>3}} fn f()->i32{g(P0)*1000+g(P{x:-3,y:(true,0.25)})*100+g(P{x:-3,y:(false,0.5)})*10+g(P{x:3,y:(true,0.5)})}",
            1223,
        },
        .{
            "fn g(x:&E)->i32{match *x{E0=>1,E1=>2,E::F=>3,_=>4}} fn f()->i32{g(&E::G(7,-9))*10000+g(&E::G(7,9))*1000+g(&E::H{a:&4})*100+g(&E::H{a:&5})*10+g(&E::F)}",
            14243,
        },
        .{
            "fn g(x:&E,k:bool)->i32{match *x{E0 if k=>1,E1=>2,_=>4}} fn f()->i32{g(&E::G(7,-9),true)*100+g(&E::G(7,-9),false)*10+g(&E::H{a:&4},true)}",
            142,
        },
        .{
            "fn g(x:&E,k:bool)->i32{match *x{E0=>1,E1 if k=>2,E::H{..} if k=>4,_=>3}} fn f()->i32{g(&E::G(7,-9),true)*1000+g(&E::H{a:&4},true)*100+g(&E::H{a:&5},true)*10+g(&E::H{a:&4},false)}",
            1243,
        },
        .{
            "fn g(x:&[i16])->i32{match x{S=>1,[]=>2,[1,..]=>3,_=>4}} fn f()->i32{g(&[1,2])*1000+g(&[])*100+g(&[1,2,3])*10+g(&[2,2])}",
            1234,
        },
        .{
            "fn g(x:&[u8])->i32{match x{b\"ab\"=>1,b\"\"=>2,_=>3}} fn f()->i32{g(&[97,98])*1000+g(&[])*100+g(&[97,99])*10+g(&[97])}",
            1233,
        },
        .{ "fn g(x:&[u8;2])->i32{match x{b\"ab\"=>1,_=>3}} fn f()->i32{g(&[97,98])*10+g(&[97,99])}", 13 },
        .{
            "fn g(x:&str)->i32{match x{T=>1,\"c\"|\"\"=>2,_=>3}} fn f()->i32{g(\"ab\")*10000+g(\"c\")*1000+g(\"\")*100+g(\"ac\")*10+g(\"abc\")}",
            12233,
        },
        .{
            "fn g(x:(u8,&str))->i32{match x{(1,\"c\")=>1,(_,T)=>2,_=>3}} fn f()->i32{g((1,\"c\"))*100+g((1,\"ab\"))*10+g((2,\"c\"))}",
            123,
        },
        .{ "fn g(x:&u8)->i32{match x{Z=>1,4=>2,_=>3}} fn f()->i32{g(&3)*100+g(&4)*10+g(&5)}", 123 },
        .{
            "fn g(x:f32)->i32{match x{N=>1,0.0=>2,-1.0..1.0=>3,2.5.. =>4,_=>5}} fn f()->i32{g(-1.5)*10000+g(-0.0)*1000+g(0.5)*100+g(7.0)*10+g(1.0)}",
            12345,
        },
        .{
            "fn g(x:[E;2])->i32{match x{A=>1,[E::F,_]=>2,_=>3}} fn f()->i32{g([E::F,E::G(1,2)])*100+g([E::F,E::F])*10+g([E::G(1,2),E::F])}",
            123,
        },
        .{
            "struct R<'a>(&'a u8,i32); impl<'a> Same for R<'a>{} enum L<'a>{X(R<'a>),Y} impl<'a> Same for L<'a>{} const Q:(L<'static>,R<'static>)=(L::X(R(&4,1)),R(&5,2)); fn g(x:(L<'_>,R<'_>))->i32{match x{Q=>1,(L::Y,_)=>2,_=>3}} fn f()->i32{let v=5; g((L::X(R(&4,1)),R(&v,2)))*100+g((L::Y,R(&v,2)))*10+g((L::X(R(&v,1)),R(&v,2)))}",
            123,
        },
        .{
            "fn g(x:&str)->i32{if let T|\"c\"=x {1} else {2}} fn f()->i32{let T=\"ab\" else {return 0}; g(\"c\")*10+g(\"d\")}",
            12,
        },
    }) |row| try run(row[0] ++ items, row[1]);
}

// The results are the ones of rustc.
test "rust.flow a guard runs for each alternative, and a parameter takes any pattern" {
    const programs = @import("programs.zig");
    var rows: programs.Rows = .{};
    const items =
        " #[lang=\"copy\"] trait Copy{} #[lang=\"drop\"] trait Drop{fn drop(&mut self);} #[lang=\"drop_glue\"] fn drop_glue<T>(_: &mut T) {} enum O{A(i32),B(i32)}";
    inline for (.{
        .{
            "fn g(x:(i32,i32),k:i32)->i32{match x{(a,_)|(_,a) if {let q=a; q==k}=>a*2,(a,b)=>a+b}} fn f()->i32{g((1,2),1)*100+g((1,2),2)*10+g((1,2),3)}",
            243,
        },
        .{
            "fn h(x:(O,O),k:i32)->i32{match x{(O::A(a)|O::B(a),O::B(b))|(O::B(b),O::A(a)) if a==k=>a*10+b,_=>7}} fn f()->i32{h((O::B(1),O::B(2)),1)*1000+h((O::B(1),O::A(2)),2)*10+h((O::A(1),O::A(2)),2)}",
            12217,
        },
        .{
            "fn g(x:(i32,i32))->i32{let mut n=0; match x{(1,_)|(_,2) if {n=n+1; false}=>0,(1|1,3|_) if {n=n+10; false}=>0,(1|2,2|3) if {n=n+100; false}=>0,_=>n}} fn f()->i32{g((1,2))}",
            122,
        },
        .{
            "fn h(x:(i32,i32),n:&mut i32)->i32{match x{(1,_)|(_,2) if let k={*n=*n+1; *n} && k>1=>k*10+x.1,(a,_)|(_,a) if let b=a+*n && b>4=>b*100+a,_=>7}} fn f()->i32{let mut n=0; let mut m=5; h((1,2),&mut n)*10000+h((3,4),&mut m)}",
            220803,
        },
        .{
            "fn g(x:(i32,i32),k:&i32,l:i32)->i32{let c=||match x{(a,_)|(_,a) if {let _=l; a==*k}=>a,_=>7}; c()} fn f()->i32{g((1,2),&2,3)*10+g((1,1),&2,3)}",
            27,
        },
        .{
            "fn p(ref mut x:i32,y@(a,_):(i32,i32),ref z:i32)->i32{*x=*x+1; *x*1000+y.1*100+a*10+*z} fn f()->i32{p(1,(3,4),5)}",
            2435,
        },
    }) |row| rows.check(programs.expectSource(row[0] ++ items, row[1]));
    try rows.end();
}

// The checks see a call: they read the inputs, then write the outputs and enter a label.
test "rust.flow inline assembly reads its inputs and writes its outputs" {
    // The function comes first, so a path names the macro.
    const asm_ = " #[macro_export] #[rustc_builtin_macro] macro_rules! asm{()=>{}}";
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f()->i32 {let x:i32; unsafe{crate::asm!(\"{}\",in(reg) x);} 1}" ++ asm_, 381 },
        .{ "fn f()->i32 {let x:i32; unsafe{crate::asm!(\"{}\",out(reg) x);} x}" ++ asm_, 0 },
        .{ "fn f()->i32 {let x:i32; unsafe{crate::asm!(\"{}\",inout(reg) x);} x}" ++ asm_, 381 },
        .{ "fn f()->i32 {let x:i32; unsafe{crate::asm!(\"{}\",inout(reg) 1=>_);} x}" ++ asm_, 381 },
        .{ "fn f()->i32 {let x:i32=1; unsafe{crate::asm!(\"{}\",out(reg) x);} x}" ++ asm_, 384 },
        .{ "fn f(mut x:i32)->i32 {let r=&x; unsafe{crate::asm!(\"{}\",out(reg) x);} *r}" ++ asm_, 506 },
        .{ "fn f(mut x:i32)->i32 {let r=&mut x; unsafe{crate::asm!(\"{}\",in(reg) x);} *r}" ++ asm_, 503 },
        .{ "fn f()->i32 {let x:i32; unsafe{crate::asm!(\"{}\",label{x=1;});} x}" ++ asm_, 381 },
        .{ "fn f()->i32 {let x:i32; unsafe{crate::asm!(\"{}\",label{x=1;},options(noreturn));} x}" ++ asm_, 0 },
        .{ "fn f()->i32 {unsafe{crate::asm!(\"\",options(noreturn));}}" ++ asm_, 0 },
    });
}

test "rust.flow callable parameters take one argument tuple" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f<F:FnOnce(i32)->i32>(g:F)->i32 {g(1)}", 0 },
        .{ "fn f<F:FnOnce(i32)->i32>(g:F)->i32 {g(1)+g(2)}", 382 },
        .{ "fn f<F:FnMut()->i32>(mut g:F)->i32 {g()+g()}", 0 },
        .{ "fn f<F:FnMut()->i32>(g:F)->i32 {g()}", 596 },
        .{
            " fn f(mut v:V) {v[0].m()} struct V(Sv); struct Sv{n:i32} impl Sv{fn m(&mut self){self.n=1;}} #[lang=\"index\"] trait Ix<I>{type Output; fn index(&self,i:I)->&Self::Output;} #[lang=\"index_mut\"] trait Im<I>:Ix<I>{fn index_mut(&mut self,i:I)->&mut Self::Output;} impl Ix<usize> for V{type Output=Sv; fn index(&self,_:usize)->&Sv{&self.0}}",
            596,
        },
        .{
            " fn f()->usize {builtin # offset_of(R,b.1)} struct R{a:u8,b:(u8,i64)} #[rustc_intrinsic] #[lang=\"offset_of\"] const fn at<T>(v:u32,f:u32)->usize;",
            0,
        },
        .{
            " fn f<'v>()->usize {builtin # offset_of(R<'v>,b)} struct R<'v>{a:&'v u8,b:u8} #[rustc_intrinsic] #[lang=\"offset_of\"] const fn at<T>(v:u32,f:u32)->usize;",
            0,
        },
        .{
            " fn f<'a>(x:&'a u8)->usize {builtin # offset_of(R<'a>,b)} struct R<'a>{a:u8,b:&'a u8} #[rustc_intrinsic] #[lang=\"offset_of\"] const fn at<T>(v:u32,f:u32)->usize;",
            0,
        },
        .{ "fn f(s:&mut (i32,(i32,i32)))->i32 {let mut k=||{s.1.0=1;}; s.1.1=2; k(); s.1.1}", 0 },
        .{ "fn f(s:&mut (i32,(i32,i32)))->i32 {let mut k=||{s.1.0=1;}; s.1.0=2; k(); s.1.0}", 506 },
        .{
            " fn f<'a>(mut p:P<&'a mut i32>) {g(*p)} fn g(_:&mut i32) {} #[lang=\"deref_mut\"] trait M:Deref{fn deref_mut(&mut self)->&mut Self::Target;} struct P<T>(T); impl<T> Deref for P<T>{type Target=T; fn deref(&self)->&T{&self.0}}",
            596,
        },
        // A raw pointer does not make the place it comes from mutable, whether or not it could be.
        .{
            " fn f<'a>(mut p:P<&'a mut i32>) {g(*p)} fn g(_:*mut i32) {} #[lang=\"deref_mut\"] trait M:Deref{fn deref_mut(&mut self)->&mut Self::Target;} struct P<T>(T); impl<T> Deref for P<T>{type Target=T; fn deref(&self)->&T{&self.0}}",
            596,
        },
        .{
            " fn f<'a>(mut p:P<&'a mut i32>) {g(*p)} fn g(_:*mut i32) {} #[lang=\"deref_mut\"] trait M:Deref{fn deref_mut(&mut self)->&mut Self::Target;} struct P<T>(T); impl<T> Deref for P<T>{type Target=T; fn deref(&self)->&T{&self.0}} impl<T> M for P<T>{fn deref_mut(&mut self)->&mut T{&mut self.0}}",
            596,
        },
        .{
            " fn f<'a>(mut p:P<&'a mut i32>) {let r:*const i32=*p;} fn g(_:*mut i32) {} #[lang=\"deref_mut\"] trait M:Deref{fn deref_mut(&mut self)->&mut Self::Target;} struct P<T>(T); impl<T> Deref for P<T>{type Target=T; fn deref(&self)->&T{&self.0}}",
            0,
        },
        .{
            " fn f(mut p:P<i32>) {g(&mut *p)} fn g(_:*mut i32) {} #[lang=\"deref_mut\"] trait M:Deref{fn deref_mut(&mut self)->&mut Self::Target;} struct P<T>(T); impl<T> Deref for P<T>{type Target=T; fn deref(&self)->&T{&self.0}} impl<T> M for P<T>{fn deref_mut(&mut self)->&mut T{&mut self.0}}",
            0,
        },
        .{
            " fn f(mut p:P<(i32,)>) {let (ref mut n,)=*p; *n=1;} #[lang=\"deref_mut\"] trait M:Deref{fn deref_mut(&mut self)->&mut Self::Target;} struct P<T>(T); impl<T> Deref for P<T>{type Target=T; fn deref(&self)->&T{&self.0}}",
            596,
        },
        .{ "fn f<F:FnMut(i32,i32)->i32>(g:&mut F)->i32 {g(1,2)+g(3,4)}", 0 },
        .{ "fn f<F:Fn(i32)->i32>(g:&F)->i32 {g(g(1))}", 0 },
        .{ "fn f<T,U,F:FnOnce(T)->U>(x:T,g:F)->U {g(x)}", 0 },
        .{ "fn f<T,U,F:Fn(T)->U>(x:T,g:F)->(U,U) {(g(x),g(x))}", 382 },
        .{ "fn f<F:FnMut(&i32)->i32>(mut g:F,mut x:i32)->i32 {let a=g(&x); x=a; g(&x)+x}", 0 },
        .{ "fn f<F:Fn(&i32)->&i32>(g:F,mut x:i32)->i32 {let r=g(&x); let n=*r; x=2; n+x}", 0 },
        .{ "fn f(y:i32)->i32 {let c=|x:i32| x+y; let r=&c; r(1)+r(2)}", 0 },
        .{ "fn f<'a,T:P<'a>>(mut t:T,x:&'a i32) {t.put(x); t.put(x)} trait P<'a>{fn put(&mut self,x:&'a i32);}", 0 },
        .{ "fn f<T:Q>(t:&mut T,x:i32) {t.put(&x)} trait Q{fn put(&mut self,x:&i32);}", 0 },
        .{ "fn f<F:Fn(&mut i32)>(g:F,mut x:i32)->i32 {g(&mut x); x=2; g(&mut x); x}", 0 },
        .{ "fn f(g:fn(&i32)) {h(g)} fn h<F:Fn(&i32)>(f:F){}", 0 },
        .{ "fn f(p:fn(&i32)->i32)->fn(&'static i32)->i32{p}", 0 },
        .{ "fn f(p:fn(&i32,&'static i32),x:i32){p(&x,&1)}", 0 },
        // `D` is found after the literal, and the lifetimes of the pointer's binder are still compared.
        .{
            "fn f<D:Has>(g:fn(&mut i32)->D::Of<'_>)->Acc<D>{let a=Acc{g}; a} trait Has{type Of<'a>;} struct My; impl Has for My{type Of<'a> =&'a mut i32;} struct Acc<D:Has>{g:fn(&mut i32)->D::Of<'_>}",
            0,
        },
        .{
            "fn f(g:fn(&mut i32)->&mut i32)->Acc<My>{let a=Acc{g}; a} trait Has{type Of<'a>;} struct My; impl Has for My{type Of<'a> =&'a mut i32;} struct Acc<D:Has>{g:fn(&mut i32)->D::Of<'_>}",
            0,
        },
    });
    try sources(false, [_]struct { enum { refused }, []const u8, u16 }{
        .{ .refused, "fn f()->&'static R {&R{a:1}} struct R{a:i32} impl D for R{fn release(&mut self){}}", 515 },
        .{
            .refused,
            "fn f(x:&mut Pr) {let mut c=||x.a.m(); x.a.m(); c();} struct Pr{a:Sv,b:Sv} struct Sv{n:i32} impl Sv{fn m(&mut self){self.n=1;}}",
            501,
        },
        .{ .refused, "fn f<F:Fn(&i32)->&i32>(g:F,mut x:i32)->i32 {let r=g(&x); x=2; *r}", 506 },
        .{ .refused, "fn f<'a,F:FnMut(&'a i32)>(mut g:F,x:i32) {g(&x)}", 597 },
        .{ .refused, "fn f<'a,T:P<'a>>(mut t:T,x:i32) {t.put(&x)} trait P<'a>{fn put(&mut self,x:&'a i32);}", 597 },
        .{
            .refused,
            "fn f<'a,T:Q<V=&'a i32>>(mut t:T,x:i32) {t.put(&x)} trait Q{type V; fn put(&mut self,x:Self::V);}",
            597,
        },
        .{
            .refused,
            "fn f(mut t:U,x:i32) {t.put(&x)} struct U; trait P<'a>{fn put(&mut self,x:&'a i32);} impl P<'static> for U{fn put(&mut self,x:&'static i32){}}",
            597,
        },
        .{ .refused, "fn f(p:fn(&'static i32)->i32)->fn(&i32)->i32{p}", 1 },
        .{ .refused, "fn f(p:fn(&i32,&'static i32),x:i32){p(&1,&x)}", 597 },
        .{
            .refused,
            "fn f(g:fn(&'static mut i32)->&'static mut i32)->Acc<My>{let a=Acc{g}; a} trait Has{type Of<'a>;} struct My; impl Has for My{type Of<'a> =&'a mut i32;} struct Acc<D:Has>{g:fn(&mut i32)->D::Of<'_>}",
            1,
        },
        .{
            .refused,
            "fn f<'x>(g:fn(&'x mut i32)->&'x mut i32)->Acc<My>{let a=Acc{g}; a} trait Has{type Of<'a>;} struct My; impl Has for My{type Of<'a> =&'a mut i32;} struct Acc<D:Has>{g:fn(&mut i32)->D::Of<'_>}",
            1,
        },
        .{
            .refused,
            "fn f<'x,D:Has>(g:fn(&'x mut i32)->D::Of<'x>)->Acc<D>{let a=Acc{g}; a} trait Has{type Of<'a>;} struct My; impl Has for My{type Of<'a> =&'a mut i32;} struct Acc<D:Has>{g:fn(&mut i32)->D::Of<'_>}",
            1,
        },
        .{ .refused, "fn f<F:FnMut(&'static i32)>(mut g:F,x:i32) {g(&x)}", 597 },
        .{ .refused, "fn f<F:Fn(&mut i32,&i32)>(g:F,mut x:i32) {g(&mut x,&x)}", 502 },
    });
}

// A refused row is an error in rustc. Flow reports it or names a gap.
test "rust.flow loans through calls, aggregates and stores" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{
            "fn f(x:&i32)->i32 {let v=wrap(x); *v.x+*v.x} struct V<'a>{x:&'a i32} fn wrap<'a>(x:&'a i32)->V<'a>{V{x}}",
            0,
        },
        .{
            "fn f(mut x:i32)->i32 {let v=wrap(&x); let n=*v.x; x=2; n+x} struct V<'a>{x:&'a i32} fn wrap<'a>(x:&'a i32)->V<'a>{V{x}}",
            0,
        },
        .{ "fn f(mut x:i32)->i32 {let v=V{x:&x}; let n=*v.x; x=2; n+x} struct V<'a>{x:&'a i32}", 0 },
        .{
            "fn f(mut x:i32,y:i32)->i32 {let mut r=&y; set(&mut r,&y); let n=*r; x=2; n+x} fn set<'a>(r:&mut &'a i32,x:&'a i32){*r=x;}",
            0,
        },
        .{
            "fn f(mut x:(i32,i32))->i32 {let a=&mut x.0; let b=V{x:&mut x.1}; *b.x=1; *a=2; *b.x} struct V<'a>{x:&'a mut i32}",
            0,
        },
        .{
            "fn f(x:&mut (i32,i32))->i32 {let v=both(x); *v.0=1; *v.1=2; x.0+x.1} fn both<'a>(x:&'a mut (i32,i32))->(&'a mut i32,&'a mut i32){(&mut x.0,&mut x.1)}",
            0,
        },
        .{
            "fn f(mut v:W)->i32 {let a=*v.next(); let b=*v.next(); a+b} struct W(i32); impl W{fn next(&mut self)->&mut i32{&mut self.0}}",
            0,
        },
        .{
            "fn f(x:i32,y:i32)->i32 {let mut it=I{x:&x,y:&y}; let a=it.next(); let b=it.next(); *a+*b} struct I<'a>{x:&'a i32,y:&'a i32} impl<'a> I<'a>{fn next(&mut self)->&'a i32{let r=self.x; self.x=self.y; r}}",
            0,
        },
        .{
            "fn f(mut v:W)->i32 {v.put(v.get()); v.get()} struct W(i32); impl W{fn put(&mut self,x:i32){self.0=x;} fn get(&self)->i32{self.0}}",
            0,
        },
        .{
            "fn f(w:&mut W)->i32 {w.put(w.get()); w.get()} struct W(i32); impl W{fn put(&mut self,x:i32){self.0=x;} fn get(&self)->i32{self.0}}",
            0,
        },
        .{ "fn f(o:O)->i32 {match o {O::A(ref x)=>*x, O::B=>0}} enum O{A(i32),B}", 0 },
        .{ "fn f<'a>(x:&'a i32)->&'a u8 {cast(x)} fn cast<A,B>(_:A)->B{loop{}}", 0 },
        .{ "fn f<'a>(x:&'a i32)->V<'a> {V{x}} struct V<'a>{x:&'a i32}", 0 },
        .{ "fn f<'a:'b,'b>(x:&'a i32,_y:&'b i32)->V<'b> {V{x}} struct V<'a>{x:&'a i32}", 0 },
        .{
            "fn f<'a,I:N<T=&'a i32>>(mut i:I)->O<I::T> {i.next()} trait N{type T; fn next(&mut self)->O<Self::T>;} enum O<T>{A(T),B}",
            0,
        },
        .{
            "fn f(x:&'static i32) {put(V{x});} trait P{} impl P for &'static i32{} impl<T:P> P for V<T>{} struct V<T>{x:T} fn put<T:P>(_:T){}",
            0,
        },
        .{ "fn f<'a>(mut x:&'a mut i32)->&'a mut i32 {x=&mut *x; x}", 0 },
        .{ "fn f(mut x:i32)->i32 {let r:&i32=cast(&x); x=2; *r} fn cast<A,B>(_:A)->B{loop{}}", 0 },
        .{ "fn f() {at(keep);} fn at(p:fn(&i32)){let x=1; p(&x)} fn keep(_:&i32){}", 0 },
        .{ "fn f(x:&dyn P) {x.put();} trait P{} impl<'a> dyn P+'a{fn put(&self){}}", 0 },
        .{ "fn f(x:&i32)->i32 {let u=U{b:x}; unsafe{*u.b}} union U<'a>{a:u32,b:&'a i32}", 0 },
        .{ "fn f<'a>(x:&'a i32) {let y:V<'a>=V{x}; y;} struct V<'a>{x:&'a i32}", 0 },
        .{
            "fn f<T:Show>(x:&T) {let g:fn(&T,&mut W<'_>)=<T as Show>::show; let mut n=0; g(x,&mut W{n:&mut n});} trait Show{fn show(&self,w:&mut W<'_>);} struct W<'a>{n:&'a mut i32}",
            0,
        },
        .{ "fn f<'a>(x:&'a i32) {let y:V<'a>=V{x}; let c=|z:i32| z; c(1); y;} struct V<'a>{x:&'a i32}", 0 },
        .{ "fn f(x:i32) {let y:&&i32=&&x; y;}", 0 },
        .{ "fn f<'a,'b>(x:&'a V<'b>)->i32 {let c=move|| *x.x; c()} struct V<'a>{x:&'a i32}", 0 },
        .{ "fn f(w:&mut W<'_>) {keep(w.b)} struct W<'b>{b:&'b mut (dyn P+'b)} trait P{} fn keep(_:&mut dyn P){}", 0 },
        .{ "fn f<'a>(x:*mut (dyn P+'a))->*const (dyn P+'a) {x as _} trait P{}", 0 },
        // A body infers the lifetime that an object leaves out.
        .{ "fn f<'a>(x:*const (dyn P+'a)) {let p:*const dyn P=x as *const dyn P;} trait P{}", 0 },
        .{ "fn f<'a>(x:R<dyn P+'a>) {let p:R<dyn P>=x;} trait P{} struct R<T:?S>(*const T);", 0 },
        .{ "fn f<'a>(g:fn()->*const (dyn P+'a)) {let p:fn()->*const dyn P=g;} trait P{}", 0 },
        .{ "fn f<'a>(x:*const (dyn P+'a)) {g::<dyn P>(x)} trait P{} fn g<T:?S>(_:*const T){}", 0 },
        .{
            "fn f<'a>(x:&'a u8) {let y:Wf<&'static u8>=mk();} struct Wf<T:Get<X=&'static u8>>(T); trait Get{type X;} impl<'a> Get for &'a u8{type X=&'a u8;} fn mk<T>()->T{loop{}}",
            0,
        },
        .{ "fn f<'a>(x:&'a u8) {let y:Own<&'a &'static u8>=mk();} struct Own<T>(T); fn mk<T>()->T{loop{}}", 0 },
        .{
            "fn f<'a>(x:&'a u8) {let y:Wf<&u8>=mk();} struct Wf<T:Get<X=&'static u8>>(T); trait Get{type X;} impl<'a> Get for &'a u8{type X=&'a u8;} fn mk<T>()->T{loop{}}",
            0,
        },
        .{
            "fn f((ref mut a,b):(Sv,i32),x:&mut Sv,mut y:Sv) {g(a); g(x); let c=&mut y.n; *c=b; let mut e=move||g(&mut y); e()} struct Sv{n:i32} fn g(s:&mut Sv){s.n=1;}",
            0,
        },
        .{ "fn f(p:*mut i32,q:&&*mut i32) {unsafe {*p=1; ***q=2; let r=&mut *p; let s=&mut *p; *s=1; *r=1;}}", 0 },
        .{ "fn f() {let mut x=1; let r=&mut x; let _=x; *r=2;}", 0 },
        .{ "fn f() {{let a=0; &a};}", 0 },
        .{ "fn f() {let _={let a=0; a};}", 0 },
        .{ "fn f(x:Bx) {x; let _=x;} struct Bx{n:i32}", 0 },
        .{ "fn f() {let _=return;}", 0 },
        .{ "fn f(x:Bx) {x; match x {_=>{}}} struct Bx{n:i32}", 0 },
        .{ "fn f() {let mut x=1; let r=&mut x; match x {_=>{}} *r=2;}", 0 },
        .{ "impl<'a> W<'a>{fn f(&self,a:&'a u8)->Self{Self{a}; Self{a:self.a}}} struct W<'a>{a:&'a u8}", 0 },
        .{
            "fn f<'a>(v:&'a i32){let x=W::<'a>::new(v,2); let y=W::<'_>::new(&3,2);} struct W<'a>{x:&'a i32} impl<'a> W<'a>{fn new<T>(x:&'a i32,y:T)->Self{W{x}}}",
            0,
        },
        .{
            "fn f(){let x=0; let y=&x as &i32; let z=Op::<&'static i32>::No; let w:Op<&i32>=Op::<&'static i32>::So(&5);} enum Op<T>{No,So(T)}",
            0,
        },
        .{
            "fn f<'a>(v:&'a i32)->i32{let c=||{let y=W::<'a>::new(v,2); *y.x}; c()} struct W<'a>{x:&'a i32} impl<'a> W<'a>{fn new<T>(x:&'a i32,y:T)->Self{Self{x}}}",
            0,
        },
        .{ "fn f(x:&mut [(i32,i32);2],i:usize)->i32 {let a=&mut x[i].1; *a=2; let [ref mut b,_]=*x; b.1=1; b.1}", 0 },
        .{
            "fn f<'a,'b>(d:&mut Dd<'a,'b>)->&'a i32 {let mut c=|| put(d); c(); d.a} struct Dd<'a,'b>{a:&'a i32,b:&'b mut i32} fn put(d:&mut Dd<'_,'_>){*d.b=1;}",
            0,
        },
        .{ "fn f<'a,'b>(v:&mut &'a i32,w:&mut &'b i32,x:&'a i32,y:&'b i32) {let mut c=|| {*v=x; *w=y;}; c()}", 0 },
        .{
            "fn f<'a,'b>(v:&mut &'a i32,w:&mut &'b i32,x:&'a i32,y:&'b i32) {let mut c=|| {let mut d=|| {*v=x; *w=y;}; d()}; c()}",
            0,
        },
        .{
            "fn f<T,F:FnOnce()->T>(g:F)->V<T> {at(|| V{x:g()})} struct V<T>{x:T} fn at<T,F:FnOnce()->V<T>>(g:F)->V<T>{g()}",
            0,
        },
        .{
            "fn f<'a>(m:&'a i32,l:&'static i32)->i32 {at(move|| {keep(l); *m})} fn at<T,F:FnOnce()->T>(g:F)->T{g()} fn keep(_:&'static i32){}",
            0,
        },
        .{
            "fn f(m:&mut Rp)->Option<&i32> {m.d.as_ref().map(|x| &x.n)} struct Rp{d:Option<Bx>} struct Bx{n:i32} enum Option<T>{N,Y(T)} impl<T> Option<T>{fn as_ref(&self)->Option<&T>{loop{}} fn map<U,F:FnOnce(T)->U>(self,g:F)->Option<U>{loop{}}}",
            0,
        },
        .{ "fn f(x:&(i32,i32))->i32 {let c=|p:&(i32,i32)| p.0; c(x)+c(&(1,2))}", 0 },
        .{ "fn f<'a>(x:&'a (i32,i32))->&'a i32 {let c=|| &x.1; c()}", 0 },
        .{ "fn f(x:&[i32],y:&(&[i32],i32))->bool {let c=|i:usize| x[i]==y.0[i]; c(1)}", 0 },
        .{ "fn f(x:&mut [i32]) {let mut c=|i:usize| {x[i]=1;}; c(1); c(2); x[0]=2;}", 0 },
        .{ "fn f(x:&mut [i32]) {let mut c=|i:usize| {x[i]=1;}; x[0]=2; c(1);}", 503 },
        .{ "fn f(x:&(dyn P+'static)) {x.put();} trait P{} impl dyn P{fn put(&self){}}", 0 },
        // The impl owes, and the method has generics of its own.
        .{ "fn f<T>(x:&(dyn P+'static)) {x.put::<T>();} trait P{} impl dyn P{fn put<T>(&self){}}", 0 },
        .{
            "fn f<'a,K>(x:H<'a,K>,n:i32) {x.put(n)} struct H<'a,K>{k:&'a K} impl<'a,K:'a> H<'a,K>{fn put<T>(self,_:T){}}",
            0,
        },
        // A pattern owes nothing for a value that is there.
        .{ "fn f<'a,B>(x:&Cw<'a,B>)->bool {match *x {Cw::A(_)=>true,Cw::O=>false}} enum Cw<'a,B:'a>{A(&'a B),O}", 0 },
        .{
            "fn f<'a,B>(x:Pw<'a,B>)->bool {match x {Pw(Cw::A(_),_)=>true,Pw(Cw::O,b)=>b}} struct Pw<'a,B:'a>(Cw<'a,B>,bool); enum Cw<'a,B:'a>{A(&'a B),O}",
            0,
        },
        // Each unnamed lifetime of a closure's signature is its own.
        .{
            "fn f<'b,'s,'f:'b+'s>(f:&'f mut Fm<'_>,s:&'s mut Option<Pa<'b>>)->Fm<'s> {f.wrap(move |b| s.put(Pa{b}))} struct Fm<'a>{b:&'a mut (dyn P+'a)} impl<'a> Fm<'a>{fn wrap<'b,'c,F>(&'b mut self,g:F)->Fm<'c> where 'b:'c,F:FnOnce(&'b mut (dyn P+'b))->&'c mut (dyn P+'c) {Fm{b:g(self.b)}}} struct Pa<'b>{b:&'b mut (dyn P+'b)} impl P for Pa<'_>{} trait P{} enum Option<T>{N,Y(T)} impl<T> Option<T>{fn put(&mut self,_:T)->&mut T{loop{}}}",
            0,
        },
        // The bound names the lifetime that the result shares with the input.
        .{
            "fn f<'a>(x:&'a mut W)->&'a mut i32 {at(x,|w| &mut w.0)} struct W(i32); fn at<'a,T,U,F:FnOnce(&mut T)->&mut U>(x:&'a mut T,g:F)->&'a mut U{g(x)}",
            0,
        },
        // A bound and an impl say the same, and the impl owes.
        .{
            "fn f<'a,T>(x:It<'a,T>) where It<'a,T>:P {x.put()} struct It<'a,T>(&'a T); trait P:S{fn put(self);} impl<'a,T:'a> P for It<'a,T>{fn put(self){}}",
            0,
        },
        // A bound's projection has the value that an impl with lifetimes of its own gives.
        .{
            "fn f(x:&i32)->bool {at(Q,x).own(|w| *w.1.0==1)} struct Q; struct W<'a>(&'a i32); trait P<I>{type O;} impl<'x> P<&'x i32> for Q{type O=W<'x>;} struct R<I,T>(I,T); impl<I,T> R<I,T>{fn map<F:FnOnce(T)->bool>(self,_:F)->bool{loop{}} fn own<F:FnOnce(R<I,T>)->bool>(self,_:F)->bool{loop{}}} fn at<I,E:P<I>>(_:E,_:I)->R<I,E::O>{loop{}}",
            0,
        },
        .{
            "fn f<'a,T>(x:Hd<'a,T>,y:&'a T)->&'a T {let _:O<Hd<T>>=O::N; keep(x.0.0)} struct Hd<'a,T>(Md<'a,T>); struct Md<'a,T>(&'a T); enum O<T>{N,Y(T)} fn keep<'a,T:'a>(x:&'a T)->&'a T {x}",
            0,
        },
        // The arguments of a trait in the middle of a path are not those of the item at its end.
        .{
            "fn f<'a,T:Fc<'a>>(x:&T)->u8 {<T as Fc<'a>>::D::text(1)} trait Fc<'a>{type D:Tx;} trait Tx{fn text(x:u8)->u8;}",
            0,
        },
        .{
            "fn f<'a,T:Fc<'a>>(x:&'a T)->&'a u8 {<T as Fc<'a>>::D::text(x)} trait Fc<'a>{type D:Tx;} trait Tx{fn text<'b,U>(x:&'b U)->&'b u8;}",
            0,
        },
        // A field's projection, fn pointer or object needs its arguments well formed, which bounds the type's own
        // lifetimes.
        .{
            "fn f<'a,'b>(_:V<'a,'b>,y:&'b u8)->&'a u8 {y} struct V<'a,'b>(<&'a &'b u8 as P>::O); trait P{type O;} impl<T> P for T{type O=T;}",
            0,
        },
        .{ "fn f<'a,'b>(_:V<'a,'b>,y:&'b u8)->&'a u8 {y} struct V<'a,'b>(for<'x> fn(&'x &'b u8,&'a &'b u8));", 0 },
        .{
            "fn f<'a,'b>(_:V<'a,'b>,y:&'b u8)->&'a u8 {y} struct V<'a,'b>(K<dyn P<&'a &'b u8>>); struct K<T:?S>(*const T); trait P<X>{}",
            0,
        },
        .{ "fn f<'a,'b>(_:V<'a,'b>,y:&'b u8)->&'a u8 {y} struct V<'a,'b>(&'a (dyn P+'b)); trait P{}", 0 },
        .{ "fn f<'a,'b>(_:V<'a,'b>,y:&'b u8)->&'a u8 {y} struct V<'a,'b>(&'a dyn P<'b>); trait P<'x>{}", 0 },
        .{ "fn f<'a,'b>(_:V<'a,'b>,y:&'b u8)->&'a u8 {y} struct V<'a,'b>(&'a fn(&'b u8));", 0 },
        // An object lasts as long as its trait asks.
        .{ "fn f<'a>(_:&'a (dyn Lst+'a),y:&'a u8)->&'static u8 {y} trait Lst:'static{}", 0 },
        .{
            "fn f<'a>(x:&'a (dyn Lst+'a))->&'a (dyn Lst+'a) {h(x)} fn h<'a>(x:&'a (dyn Lst+'a))->&'a (dyn Lst+'a){x} trait Lst:'static{}",
            0,
        },
        .{ "fn f<'a>(x:&'a u8) {h(x);} fn h<'a>(x:&'a u8)->&'a (dyn Lst+'a){loop{}} trait Lst{}", 0 },
        // A projection outlives what a signature, its declaration or its arguments say.
        .{ "fn f<'a,T:P>(x:&'a T)->&'a T::O {x.get()} trait P{type O; fn get(&self)->&Self::O;}", 0 },
        .{ "fn f<'a,T:P>(x:&'a T::O)->&'a T::O {g(x)} trait P{type O;} fn g<U>(x:&U)->&U {x}", 0 },
        .{ "fn f<'a,T:P+'a>(x:T::O,y:&'a i32) {keep(x,y)} trait P{type O;} fn keep<'a,U:'a>(_:U,_:&'a i32){}", 0 },
        .{ "fn f<T:P>(x:T::O) {keep(x)} trait P{type O:'static;} fn keep<U:'static>(_:U){}", 0 },
    });
    try sources(false, [_]struct { enum { refused }, []const u8, u16 }{
        .{
            .refused,
            "fn f<'a>(x:&'a u8) {<u8 as Fc<'static>>::D::text(V(x))} struct V<'a>(&'a u8); trait Fc<'a>{type D:Tx<'a>;} trait Tx<'a>{fn text(x:V<'a>);} impl<'a> Fc<'a> for u8{type D=W<'a>;} struct W<'a>(&'a u8); impl<'a> Tx<'a> for W<'a>{fn text(x:V<'a>){}}",
            1,
        },
        // The fields of a type need these bounds, and nobody wrote them.
        .{
            .refused,
            "fn f<T>() {let _:O<Hd<'static,T>>=O::N;} struct Hd<'a,T>(Md<'a,T>); struct Md<'a,T>(&'a T); enum O<T>{N,Y(T)}",
            310,
        },
        // A lifetime that a fn pointer binds bounds no lifetime of the type that holds it.
        .{
            .refused,
            "fn f<'a,'b>(_:V<'a,'b>,y:&'b u8)->&'a u8 {y} struct V<'a,'b>(for<'x> fn(&'x &'b u8,&'a u8));",
            1,
        },
        .{ .refused, "fn f<'a,'b>(_:V<'a,'b>,y:&'a u8)->&'b u8 {y} struct V<'a,'b>(&'a (dyn P+'b)); trait P{}", 1 },
        .{ .refused, "fn f<'a>(_:&'a (dyn Lst+'a),y:&'a u8)->&'static u8 {y} trait Lst{}", 1 },
        .{ .refused, "fn f<'a>(x:&'a u8) {h(x);} fn h<'a>(x:&'a u8)->&'a (dyn Lst+'a){loop{}} trait Lst:'static{}", 1 },
        .{
            .refused,
            "fn f<'c>(x:&'c u8) {let _:O<Hd<'static,&'c u8>>=O::N;} struct Hd<'a,T>(Md<'a,T>); struct Md<'a,T>(&'a T); enum O<T>{N,Y(T)}",
            1,
        },
        .{
            .refused,
            "fn f(mut x:i32)->i32 {let v=wrap(&x); x=2; *v.x} struct V<'a>{x:&'a i32} fn wrap<'a>(x:&'a i32)->V<'a>{V{x}}",
            506,
        },
        .{
            .refused,
            "fn f(x:&mut [(i32,i32);2],i:usize)->i32 {let a=&mut x[i].1; let [ref mut b,_]=*x; *a=2; b.1=1; b.1}",
            499,
        },
        .{ .refused, "fn f(mut x:i32)->i32 {let u=U{b:&x}; x=2; unsafe{*u.b}} union U<'a>{a:u32,b:&'a i32}", 506 },
        .{
            .refused,
            "fn f(e:E)->i32 {if let E::A(x)=e {x;} if let E::A(_)=e {1} else {0}} struct M; enum E{A(M),B(M)}",
            382,
        },
        .{ .refused, "fn f(e:E) {if let E::A(x)=e {x;} e;} struct M; enum E{A(M),B(M)}", 382 },
        .{ .refused, "fn f<'a,'b>(x:&'a i32,y:&'b i32)->&'a i32 {let c=move|| {x; y}; c()}", 1 },
        .{ .refused, "fn f<'a>(r:&mut &'a i32,y:i32) {let mut c=|| {*r=&y;}; c()}", 597 },
        .{ .refused, "fn f<'a,'b>(x:&'a mut (dyn P+'b))->&'a mut (dyn P+'static) {x} trait P{}", 1 },
        .{ .refused, "fn f<'a,'b>(x:&'a mut &'b mut (dyn P+'static))->&'a mut &'b mut (dyn P+'b) {x} trait P{}", 1 },
        .{ .refused, "fn f<'a>(x:*mut (dyn P+'a))->*const (dyn P+'static) {x as _} trait P{}", 1 },
        .{ .refused, "fn f<'a>(x:*const (dyn P+'a))->*const dyn P {x as *const dyn P} trait P{}", 1 },
        .{ .refused, "fn f<'a>(x:*const (dyn P+'a)) {let p:*const (dyn P+'static)=x;} trait P{}", 1 },
        .{
            .refused,
            "fn f<'a>(x:*const (dyn P+'a)) {let p:&*const <i32 as O>::X=&x;} trait P{} trait O{type X:?S;} impl O for i32{type X=dyn P;}",
            1,
        },
        .{
            .refused,
            "fn f<'a>(x:*const (dyn I<X=dyn P+'a>+'a)) {let p:*const dyn I<X=dyn P>=x;} trait P{} trait I{type X:?S;}",
            1,
        },
        .{
            .refused,
            "fn f<'a>(x:&'a u8) {let y:Own<Wf<&'a u8>>=mk();} struct Own<T>(T); struct Wf<T:Get<X=&'static u8>>(T); trait Get{type X;} impl<'a> Get for &'a u8{type X=&'a u8;} fn mk<T>()->T{loop{}}",
            1,
        },
        .{ .refused, "fn f<'a>(x:&'a u8) {let y:&'static &'a u8=mk();} fn mk<T>()->T{loop{}}", 1 },
        .{
            .refused,
            "fn f<'a>(x:&'a u8) {let y:fn(Wf<&'a u8>)=mk();} struct Wf<T:Get<X=&'static u8>>(T); trait Get{type X;} impl<'a> Get for &'a u8{type X=&'a u8;} fn mk<T>()->T{loop{}}",
            1,
        },
        .{
            .refused,
            "fn f<'a>(x:&'a u8) {let y:*const H<&'a u8>=mk();} struct H<T:'static>(T); fn mk<T>()->T{loop{}}",
            1,
        },
        .{ .refused, "fn f<'a,'b>(v:&mut &'a i32,x:&'b i32) {let mut c=|| {*v=x;}; c()}", 1 },
        .{ .refused, "fn f<'a,'b>(v:&mut &'a i32,x:&'b i32) {let mut c=|| {let mut d=|| {*v=x;}; d()}; c()}", 1 },
        .{ .refused, "fn f(mut x:i32)->i32 {let mut r=&1; let mut c=|| {r=&x;}; c(); x=2; *r}", 506 },
        .{
            .refused,
            "fn f<'a,'b>(x:&'a i32,y:&'b i32)->&'b i32 {let c=|| {y; V{x}}; c().x} struct V<'a>{x:&'a i32}",
            1,
        },
        .{ .refused, "fn f<'a>(v:&mut &'a i32,y:i32) {let mut c=|z| {*v=z;}; c(&y)}", 597 },
        .{
            .refused,
            "fn f<'a,'b>(v:&mut &'a i32,x:&'b i32) {let mut c=|z:V<'b>| {*v=z.x;}; c(V{x})} struct V<'a>{x:&'a i32}",
            1,
        },
        .{
            .refused,
            "fn f<'a>(m:&'a i32,l:&'a i32)->i32 {at(move|| {keep(l); *m})} fn at<T,F:FnOnce()->T>(g:F)->T{g()} fn keep(_:&'static i32){}",
            1,
        },
        .{
            .refused,
            "fn f<'b,'s,'f:'s>(f:&'f mut Fm<'_>,s:&'s mut Option<Pa<'b>>)->Fm<'s> {f.wrap(move |b| s.put(Pa{b}))} struct Fm<'a>{b:&'a mut (dyn P+'a)} impl<'a> Fm<'a>{fn wrap<'b,'c,F>(&'b mut self,g:F)->Fm<'c> where 'b:'c,F:FnOnce(&'b mut (dyn P+'b))->&'c mut (dyn P+'c) {Fm{b:g(self.b)}}} struct Pa<'b>{b:&'b mut (dyn P+'b)} impl P for Pa<'_>{} trait P{} enum Option<T>{N,Y(T)} impl<T> Option<T>{fn put(&mut self,_:T)->&mut T{loop{}}}",
            1,
        },
        .{
            .refused,
            "fn f(x:&mut i32) {at(x,|w| {keep(w); w})} fn keep(_:&'static i32){} fn at<'a,T,U,F:FnOnce(&mut T)->&mut U>(x:&'a mut T,g:F)->&'a mut U{g(x)}",
            1,
        },
        // A local has one lifetime for the whole body, as in the language.
        .{ .refused, "fn f<'a>(x:&'a i32,y:&i32)->&'a i32 {let mut p=y; p=x; p}", 1 },
        .{
            .refused,
            "fn f<'a,T>(x:It<'a,T>) where It<'static,T>:P {x.put()} struct It<'a,T>(&'a T); trait P:S{fn put(self);} impl<T> P for It<'static,T>{fn put(self){}}",
            1,
        },
        .{
            .refused,
            "fn f(l:i32)->i32 {at(|| {keep(&l); 1})} fn at<T,F:FnOnce()->T>(g:F)->T{g()} fn keep(_:&'static i32){}",
            597,
        },
        .{ .refused, "fn f<'a,'b>(x:&'a (i32,i32),y:&'b i32)->&'b i32 {let c=|| &x.1; y; c()}", 1 },
        .{ .refused, "fn f(mut x:(i32,i32))->i32 {let c=|p:&(i32,i32)| p.0; let r=&x; x.0=2; c(r)}", 506 },
        .{ .refused, "fn f(a:&Sv) {g(&mut *a)} struct Sv{n:i32} fn g(s:&mut Sv){s.n=1;}", 596 },
        .{ .refused, "fn f(mut a:&Sv) {a.m()} struct Sv{n:i32} impl Sv{fn m(&mut self){self.n=1;}}", 596 },
        .{ .refused, "fn f(a:&&mut Sv)->i32 {let r=&mut a.n; *r} struct Sv{n:i32}", 596 },
        .{ .refused, "fn f(x:&i32)->*mut i32 {&raw mut *x}", 596 },
        .{ .refused, "unsafe fn f(x:*const i32)->*mut i32 {&raw mut *x}", 596 },
        .{ .refused, "fn f(x:i32)->*mut i32 {&raw mut x}", 596 },
        .{ .refused, "fn f(a:&&mut i32) {**a=1;}", 594 },
        .{ .refused, "fn f(a:&(i32,i32)) {a.0=1;}", 594 },
        .{ .refused, "fn f(a:(i32,i32)) {a.0=1;}", 594 },
        .{
            .refused,
            "fn f(s:Sv) {let mut c=move||s.m(); c()} struct Sv{n:i32} impl Sv{fn m(&mut self){self.n=1;}}",
            596,
        },
        .{ .refused, "fn f(x:i32) {let mut c=move||{x=1;}; c()}", 594 },
        .{ .refused, "fn f(x:&Sv) {let mut c=||x.m(); c()} struct Sv{n:i32} impl Sv{fn m(&mut self){self.n=1;}}", 596 },
        .{
            .refused,
            "fn f(x:&Sv) {x.m()} static T:Sv=Sv{n:1}; struct Sv{n:i32} impl Sv{fn m(&mut self){self.n=1;}}",
            596,
        },
        .{ .refused, "fn f() {let _={let a=0; &a};}", 597 },
        .{ .refused, "fn f() {let _:_={let a=0; &a};}", 597 },
        .{ .refused, "fn f() {let _:&i32={let a=0; &a};}", 597 },
        .{ .refused, "fn f() {let a=3; let r:&'static i32=&a; loop {}}", 597 },
        .{ .refused, "fn f<'a>(a:&'a i32) {let b=3; let r:&'static i32=&b; while true {} loop {}}", 597 },
        .{ .refused, "fn f() {match {let a=0; &a} {_=>{}}}", 597 },
        .{ .refused, "fn f(x:&i32) {let _=if *x==1 {x} else {let a=0; &a};}", 597 },
        .{ .refused, "fn f(x:&i32) {let y; {let a=0; y=&a;} let _=y;}", 597 },
        .{
            .refused,
            "fn f(s:&mut i32) {poke(near(&My(s)),s)} struct My<'a>(&'a mut i32); fn near<'a,'b>(x:&'b My<'a>)->&'b i32 {x.0} fn poke(x:&i32,y:&mut i32) {*y=*x;}",
            499,
        },
        .{
            .refused,
            "fn f(s:&mut i32) {My(s).near().poke(s)} struct My<'a>(&'a mut i32); impl<'a> My<'a>{fn near<'b>(&'b self)->&'b W {&W}} struct W; impl W{fn poke(&self,y:&mut i32){}}",
            499,
        },
        .{ .refused, "fn f() {let x=0; At::<&'static i32>(&x);} struct At<T>(T);", 597 },
        .{ .refused, "impl W<&'static u8>{fn f(){let x=0; Self(&x);}} struct W<T>(T);", 597 },
        .{ .refused, "impl W<&'static u8>{fn f(){let x=0; Self{a:&x};}} struct W<T>{a:T}", 597 },
        .{
            .refused,
            "fn f<'a>(_:&'a i32){let v=22; let x=W::<'a>::new(&v,2);} struct W<'a>{x:&'a i32} impl<'a> W<'a>{fn new<T>(x:&'a i32,y:T)->Self{W{x}}}",
            597,
        },
        .{ .refused, "fn f(){let x=0; k::<&'static i32>(&x);} fn k<T>(_:T){}", 597 },
        .{ .refused, "fn f(){let x=0; k::<'static>(&x);} fn k<'a>(_:&'a i32)->&'a i32 where 'a:'a {loop{}}", 597 },
        .{
            .refused,
            "fn f(){let x=0; <&'static i32 as Tk>::t(&x);} trait Tk{fn t(self);} impl<'a> Tk for &'a i32{fn t(self){}}",
            597,
        },
        .{ .refused, "fn f(){let x=0; let y=Op::<&'static i32>::So(&x);} enum Op<T>{No,So(T)}", 597 },
        .{ .refused, "fn f(){let x=0; let y=&x as &'static i32;}", 597 },
        .{ .refused, "fn f(){let x=0; Mm.k::<&'static i32>(&x);} struct Mm; impl Mm{fn k<T>(&self,_:T){}}", 597 },
        .{ .refused, "fn f(x:i32) {let y:V<'static>=V{x:&x}; y;} struct V<'a>{x:&'a i32}", 597 },
        .{ .refused, "fn f<'a,'b>(x:&'a i32,_:&'b i32) {let y:V<'b>=V{x}; y;} struct V<'a>{x:&'a i32}", 1 },
        .{ .refused, "fn f(x:i32) {let y:&&'static i32=&&x; y;}", 597 },
        .{ .refused, "fn f(x:i32) {let c=|z:i32| {let y:V<'static>=V{x:&z}; y;}; c(x);} struct V<'a>{x:&'a i32}", 597 },
        .{ .refused, "fn f(mut x:i32)->i32 {let v=V{x:&x}; x=2; *v.x} struct V<'a>{x:&'a i32}", 506 },
        .{
            .refused,
            "fn f(mut x:i32,y:i32)->i32 {let mut r=&y; set(&mut r,&x); x=2; *r} fn set<'a>(r:&mut &'a i32,x:&'a i32){*r=x;}",
            506,
        },
        .{
            .refused,
            "fn f<'a>(mut r:&'a i32,y:i32)->&'a i32 {set(&mut r,&y); r} fn set<'a>(r:&mut &'a i32,x:&'a i32){*r=x;}",
            597,
        },
        .{ .refused, "fn f<'a>(r:&mut &'a i32,y:i32) {set(r,&y);} fn set<'a>(r:&mut &'a i32,x:&'a i32){*r=x;}", 597 },
        .{
            .refused,
            "fn f(mut x:i32)->i32 {let v=wrap(wrap(&x)); x=2; *v.x.x} struct V<T>{x:T} fn wrap<T>(x:T)->V<T>{V{x}}",
            506,
        },
        .{
            .refused,
            "fn f(mut x:i32)->i32 {let a=V{x:&x}; let mut b=V{x:&1}; b.x=a.x; x=2; *b.x} struct V<'a>{x:&'a i32}",
            506,
        },
        .{ .refused, "fn f(x:i32) {keep(&x);} fn keep(_:&'static i32){}", 597 },
        .{ .refused, "fn f<'a>(x:&'a i32)->V<'static> {V{x}} struct V<'a>{x:&'a i32}", 1 },
        .{ .refused, "fn f<'a,'b>(x:&'a i32,_y:&'b i32)->V<'b> {V{x}} struct V<'a>{x:&'a i32}", 1 },
        .{ .refused, "fn f<'a>(x:&'a i32)->V<&'static i32> {V{x}} struct V<T>{x:T}", 1 },
        .{ .refused, "fn f<'a>(x:&'a i32) {V{x};} struct V{x:&'static i32}", 1 },
        .{ .refused, "fn f(x:i32) {let k:fn(&'static i32)=keep; k(&x);} fn keep(_:&'static i32){}", 597 },
        .{ .refused, "fn f(x:&dyn P) {x.put();} trait P{} impl dyn P{fn put(&self){}}", 521 },
        .{ .refused, "fn f<T>(x:&dyn P) {x.put::<T>();} trait P{} impl dyn P{fn put<T>(&self){}}", 521 },
        .{ .refused, "fn f(x:i32) {H{k:&x}.put(1)} struct H<K>{k:K} impl<K:'static> H<K>{fn put<T>(self,_:T){}}", 597 },
        .{ .refused, "fn f(x:i32)->i32 {let v=V(&x); match v {V(y)=>*y}} struct V<T:'static>(T);", 597 },
        .{ .refused, "fn f<T:P>(x:T::O) {keep(x)} trait P{type O;} fn keep<U:'static>(_:U){}", 1 },
        .{ .refused, "fn f<'a,'b,T:P>(x:&'a T::O,_y:&'b i32)->&'b T::O {x} trait P{type O;}", 1 },
        .{ .refused, "fn f(x:i32) {call(keep,&x);} fn keep(_:&'static i32){} fn call<A>(g:fn(A),a:A){g(a)}", 597 },
        .{ .refused, "fn f<'a>(x:&'a i32) {want(x);} fn want<T:'static>(_:T){}", 521 },
        .{ .refused, "fn f<'a>(x:&'a i32) {want::<&'a i32>(x);} fn want<T:'static>(_:T){}", 1 },
        .{ .refused, "fn f<'a>(x:&'a i32) {keep::<&'static i32>(x);} fn keep<T>(_:T){}", 521 },
        .{ .refused, "fn f<'a>(x:&'a i32) {V::<&'static i32>{x};} struct V<T>{x:T}", 1 },
        .{
            .refused,
            "fn f<'a>(x:&'a i32) {V::<&'static i32>::put(x);} struct V<T>{x:T} impl<T> V<T>{fn put(_:T){}}",
            521,
        },
        .{
            .refused,
            "fn f<'a>(x:&'a i32) {<&'static i32 as P>::put(x);} trait P{fn put(self);} impl P for &i32{fn put(self){}}",
            521,
        },
        .{ .refused, "fn f<'a>(x:&'a i32) {let c=|y:&'static i32| {y;}; c(x);}", 1 },
        .{ .refused, "fn f<'a>(x:&'a i32)->&'static i32 {let c=|y| y; c(x)}", 1 },
        .{ .refused, "fn f(x:i32) {let mut s=&0; let mut c=|y:&i32| {s=y;}; c(&x);}", 521 },
        .{ .refused, "fn f(x:i32) {put(&x);} trait P{} impl P for &'static i32{} fn put<T:P>(_:T){}", 597 },
        .{
            .refused,
            "fn f(x:i32) {put(V{x:&x});} trait P{} impl P for &'static i32{} impl<T:P> P for V<T>{} struct V<T>{x:T} fn put<T:P>(_:T){}",
            597,
        },
        .{
            .refused,
            "fn f(x:i32) {U.put(&x);} struct U; trait Q{type V; fn put(&self,x:Self::V);} impl Q for U{type V=&'static i32; fn put(&self,_:&'static i32){}}",
            597,
        },
        .{ .refused, "fn f<'a>(out:&mut &'a mut i32,y:&'a mut i32,z:&'a mut i32) {*out=&mut *y; *y=1; *out=z;}", 506 },
        .{ .refused, "fn f<'a>(x:&'a mut i32) {let r:&'static mut i32=&mut *x; *r=1;}", 1 },
        .{ .refused, "fn f(x:i32) {keep(&x);} fn keep<T:'static>(_:T){}", 597 },
        .{
            .refused,
            "fn f(mut w:W)->i32 {let a=w.next(); let b=w.next(); *a+*b} struct W(i32); impl W{fn next(&mut self)->&mut i32{&mut self.0}}",
            499,
        },
        .{ .refused, "fn f(mut w:W)->i32 {both(&w,&mut w)} struct W(i32); fn both(a:&W,_:&mut W)->i32{a.0}", 502 },
        .{
            .refused,
            "fn f(mut w:W)->i32 {let v=view(&w); w.0=2; *v.r} struct W(i32); struct V<'a>{r:&'a i32} fn view(w:&W)->V<'_>{V{r:&w.0}}",
            506,
        },
        .{
            .refused,
            "fn f(mut w:W)->i32 {let v=short(&w); w.0=2; *v} struct W(i32); fn short<'a,'b:'a>(w:&'b W)->&'a i32{&w.0}",
            506,
        },
        .{
            .refused,
            "fn f(y:i32)->i32 {let mut n=N{x:&y,y:1}; tie(&mut n); n.y} struct N<'a>{x:&'a i32,y:i32} fn tie<'a>(n:&'a mut N<'a>){n.x=&n.y;}",
            503,
        },
        .{
            .refused,
            "fn f(mut x:i32)->i32 {let v:U=turn(V(&x)); x=2; *v.0} struct V<'a>(&'a i32); struct U<'a>(&'a i32); trait Turn<T>{fn turn(self)->T;} impl<'a> Turn<U<'a>> for V<'a>{fn turn(self)->U<'a>{U(self.0)}} fn turn<A:Turn<B>,B>(_:A)->B{loop{}}",
            506,
        },
        .{
            .refused,
            "fn f(mut x:i32)->i32 {let r:&i32=turn(&x); x=2; *r} trait Turn<T>{} impl<'a> Turn<&'a i32> for &'a i32{} fn turn<A:Turn<B>,B>(_:A)->B{loop{}}",
            506,
        },
        .{
            .refused,
            "fn f(y:i32)->&'static i32 {turn(&y)} trait Turn<T>{} impl<'a> Turn<&'a i32> for &'a i32{} fn turn<A:Turn<B>,B>(_:A)->B{loop{}}",
            515,
        },
    });
}

fn iteration(arena: *heap.ArenaAllocator, ts: ty.Types, b: *const Body) !usize {
    defer _ = arena.reset(.retain_capacity);
    const out = try flow.run(arena.allocator(), ts, &b.h, &b.types, .i32, true);
    if (out != .body) return error.UnexpectedFlowFault;
    mem.doNotOptimizeAway(out.body.statements.ptr);
    return out.body.statements.len;
}

test "rust.flow.speed straight line scaling" {
    var input = heap.ArenaAllocator.init(t.allocator);
    defer input.deinit();
    var work = heap.ArenaAllocator.init(t.allocator);
    defer work.deinit();
    const a = input.allocator();
    const ts = try types(a);
    for ([_]usize{ 100, 1000 }) |n| {
        const b = try fixture(a, ts, .speed, n);
        const size = try iteration(&work, ts, &b);
        try t.expect(size >= n);
        if (@import("builtin").mode != .fast) continue;
        const clock = std.Io.Clock.awake;
        const start = clock.now(t.io);
        const reps = 256_000 / n;
        for (0..reps) |_| try t.expectEqual(size, try iteration(&work, ts, &b));
        const elapsed = start.durationTo(clock.now(t.io)).nanoseconds;
        const rate = @as(f64, @floatFromInt(reps)) * 1000 / @as(f64, @floatFromInt(elapsed));
        const bytes = "fn f()->i32{let mut x=4;x}".len + "x=7;".len * n;
        const nodes = b.types.expr_ty.len + b.types.pat_ty.len;
        debug.print("rust.flow warm 1 core {d} typed nodes/body {d} bodies {d:.3} M nodes/s {d:.2} source MB/s\n", .{
            nodes,                                 reps,
            rate * @as(f64, @floatFromInt(nodes)), rate * @as(f64, @floatFromInt(bytes)),
        });
    }
}

const Input = struct {
    threadlocal var source: []const u8 = "";

    fn read(_: A, _: []const u8) anyerror![]const u8 {
        return source;
    }
};

test "rust.flow source through lowered graphs" {
    try sources(true, [_]struct { []const u8, u128 }{
        .{ "fn f()->i32{let x=7;match x{0=>1,_=>x+3}}", 10 },
        .{ "fn f()->i32{match 5 {x if x<4=>0, x if x==5=>x+1, _=>2}}", 6 },
        .{ "fn f()->i32{match 7 {0..=2=>1, 3|7=>3, _=>2}}", 3 },
        .{ "fn f()->i32{loop{break 9;}}", 9 },
        .{ "fn f()->i32{let mut x=1;if x==1{x=8;}x}", 8 },
        .{ "fn f()->i32{let x=12;x/3}", 4 },
        .{ "fn f()->i32{let x=8;let ref y=x;*y}", 8 },
        .{ "fn f()->i32{let mut x=4;let r=&x;let y=*r;x=7;x}", 7 },
        .{ "fn f()->i32{if let 1=1 && true {9}else{3}}", 9 },
        .{ "fn f()->i32{let 1=2 else{return 7};3}", 7 },
        .{ "fn f()->i32{if false && true {1}else{5}}", 5 },
    });
}

test "rust.flow parameter cleanup shares suffix and unwinds in reverse order" {
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const ts = try types(a);
    const input = try fixture(a, ts, .destructors, 0);
    var facts: @import("../flow/build/facts.zig").Facts = .{};
    try facts.behavior.put(a, input.types.local_ty[0], .drop);
    const b = try @import("../flow/build/mod.zig").withFacts(a, ts, &input.h, &input.types, .i32, true, facts);
    const checked = try flow.lower(a, ts, &b);
    try t.expect(checked == .body);
    const traced = try traceDrops(a, ts, checked.body);
    try t.expectEqual(321, try eval(a, ts, &traced, &.{ 1, 2, 1 }));
    try t.expectEqual(21, try eval(a, ts, &traced, &.{ 1, 2, std.math.maxInt(i32) }));
    const op = b.blocks[0].terminator.assert;
    const normal = b.blocks[@backingInt(op.target)].terminator.drop;
    const cleanup = b.blocks[@backingInt(op.unwind.cleanup)].terminator.drop;
    try t.expectEqual(2, @backingInt(normal.place.local));
    try t.expectEqual(normal.place.local, cleanup.place.local);
    try t.expectEqual(normal.unwind.cleanup, cleanup.target);
    try t.expectEqual(1, @backingInt(b.blocks[@backingInt(cleanup.target)].terminator.drop.place.local));
    try t.expectEqual(1, @backingInt(b.blocks[@backingInt(normal.target)].terminator.drop.place.local));
}

test "rust.flow typed bodies including 4711 continue and 4498 impl outlives" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{
            "fn f(b:bool){loop{let x=R(1); if b {take(x); continue;} look(&x); break;}} struct R(i32); fn take(_:R){} fn look(_:&R){}",
            0,
        },
        .{
            "fn f(b:bool){loop{let x=R(1); if b {match b {true=>take(x),false=>{}} continue;} look(&x); break;}} struct R(i32); fn take(_:R){} fn look(_:&R){}",
            0,
        },
        .{
            "impl<'a:'static> V<'a>{fn visit(x:&'a str)->R{let root:&'static str=x; R{root}}} struct V<'a>(&'a str); struct R{root:&'static str}",
            0,
        },
        .{
            "impl<'a> V<'a>{fn visit(x:&'a str)->R{let root:&'static str=x; R{root}}} struct V<'a>(&'a str); struct R{root:&'static str}",
            1,
        },
        .{ "fn f(x:&mut &mut i32)->i32 {**x=3; **x}", 0 },
        .{ "fn f(x:&mut &i32)->i32 {**x=3; **x}", 594 },
        .{ "fn f(x:&&mut i32)->i32 {**x=3; **x}", 594 },
        .{ "fn f(x:&mut &mut i32)->i32 {let y=&**x; **x=3; *y}", 506 },
        .{ "fn f(x:&&i32)->i32 {let y=&1i32; **x+*y}", 0 },
        .{ "fn f(x:&mut i32)->i32 {let y=&*x; let z=&*y; *z}", 0 },
        .{ "fn f(x:&mut i32)->i32 {let y=&*x; *x=3; *y}", 506 },
        .{ "fn f(x:&mut i32)->i32 {let y=&mut *x; *y=3; *x}", 0 },
        .{ "fn f(x:&[i32],i:usize)->i32 {x[i]}", 0 },
        .{ "fn f(x:&mut [i32],i:usize)->i32 {let y=&x[i]; x[0]=2; *y}", 506 },
        .{ "fn f(x:i32)->i32 {let y=&(x+1); *y}", 0 },
        .{ "fn f(x:i32)->i32 {let ref y=4; x+*y}", 0 },
        .{ "fn f(x:&i32)->&i32 {&*x}", 0 },
        .{ "fn f(x:&(i32,i32))->&i32 {&x.1}", 0 },
        .{ "fn f(x:&'static i32)->i32 {let y:&'static i32=x; *y}", 0 },
        .{ "fn f(x:i32)->i32 {let y:&'static i32=&x; *y}", 597 },
        .{ "fn f(x:i32)->i32 {(x,2).0}", 0 },
        .{ "fn f(x:i32)->i32 {let y=&(x,2).0; *y}", 0 },
        .{ "fn f(x:i32)->i32 {let a=[x,2]; let r:&[i32]=&a; r[0]}", 0 },
        .{ "fn f(x:&mut &mut i32)->i32 {let y=*x; *y}", 507 },
        .{ "fn f(x:&[&mut i32])->i32 {let y=x[0]; *y}", 508 },
        .{ "fn f(x:&mut i32)->i32 {let y=&mut *x; let z=&mut *x; *y+*z}", 499 },
        .{ "fn f(x:&mut i32)->i32 {let y=&mut *x; *x+*y}", 503 },
        .{ "fn f(_:i32)->&'static [i32] {&[1,2,3]}", 0 },
        .{ "fn f(_:i32)->&'static (i32,bool) {&(4,true)}", 0 },
        .{ "fn f<'a,'b>(x:&'a [&'b i32])->&'a [&'a i32] {x}", 0 },
        .{ "fn f(_:i32)->&'static [&'static str] {&[\"one\",\"two\"]}", 0 },
        .{ "fn f<'a,'b>(x:&'a mut [&'b i32])->&'a mut [&'a i32] {x}", 1 },
        .{ "fn f<'a>(x:&'a [&'a i32])->&'a [&'static i32] {x}", 1 },
        .{ "fn f(_:i32)->&'static i32 {&42}", 0 },
        .{ "fn f(_:i32)->&'static i32 {let y=&42; y}", 0 },
        .{ "fn f(mut x:i32,y:i32,b:bool)->i32 {let r=if b{&x}else{&y}; x=3; *r}", 506 },
        .{ "fn f(mut x:i32,y:i32,b:bool)->i32 {let r=if b{&x}else{x=3; &y}; *r}", 0 },
        .{ "fn f(mut x:i32,y:i32)->i32 {let mut r=&x; let n=*r; r=&y; x=3; *r+n}", 0 },
        .{
            "fn f(x:i32,mut y:i32)->i32 {let z=first(&x,&y); let n=*z; y=2; n+y} fn first<'a>(a:&'a i32,b:&'a i32)->&'a i32{a}",
            0,
        },
        .{
            "fn f(x:i32,mut y:i32)->i32 {let z=first(&x,&y); y=2; *z+y} fn first<'a>(a:&'a i32,b:&'a i32)->&'a i32{a}",
            506,
        },
        .{ "fn f<'a>(x:&'a i32,y:&'a i32)->&'a i32 {first(x,y)} fn first<'a>(a:&'a i32,b:&'a i32)->&'a i32{a}", 0 },
        .{ "fn f<'a,'b>(x:&'a i32,y:&'b i32)->&'a i32 {first(x,y)} fn first<'a>(a:&'a i32,b:&'a i32)->&'a i32{a}", 1 },
        .{ "fn f(x:i32,mut y:i32)->i32 {let z=first(&x,&y); y=2; *z+y} fn first<'a>(a:&'a i32,b:&i32)->&'a i32{a}", 0 },
        .{ "fn f(mut x:i32,y:i32)->i32 {let z=first(&x,&y); x=2; *z} fn first<'a>(a:&'a i32,b:&i32)->&'a i32{a}", 506 },
        .{ "fn f(x:&i32)->&i32 {keep(x)} fn keep(x:&i32)->&i32{x}", 0 },
        .{ "fn f(mut x:i32)->i32 {let y=keep(&x); x=3; *y} fn keep(x:&i32)->&i32{x}", 506 },
        .{ "fn f(x:i32)->&'static i32 {keep(&x)} fn keep(x:&i32)->&i32{x}", 515 },
        .{ "fn f()->&'static i32 {let x=1; &x}", 515 },
        .{ "fn f()->&'static i32 {let x=1; let y=&x; &*y}", 515 },
        .{ "fn f()->i32 {let y; {let x=1; y=&x;} *y}", 597 },
        .{ "fn f(mut x:i32)->i32 {let p=pair(&x); x=1; p.0+x} fn pair(x:&i32)->(i32,i32){(*x,1)}", 0 },
        .{ "fn f(x:&i32)->i32 {x+2i32}", 0 },
        .{ "fn f(x:&[i32])->i32 {match x { [a,..,b]=>*a+*b, [a]=>*a, []=>0 }}", 0 },
        .{ "fn f<T:Q>(x:T::V)->T::V {x} trait Q{type V;}", 0 },
        .{ "fn f(x:R)->R {x} type U=i32; struct R(U);", 0 },
        .{ "fn f<T,const N:usize>(x:[T;N])->[T;N] {x}", 0 },
        .{ "fn f<T>(x:R<T>)->R<T> {x} struct R<T>(T);", 0 },
        .{ "fn f<T>(x:T)->T {x}", 0 },
        .{ "fn f<T>(x:T)->T {pass(x)} fn pass<U>(u:U)->U{u}", 0 },
        .{ "fn f(x:&i32)->&i32 {pass(x)} fn pass<U>(u:U)->U{u}", 0 },
        .{ "fn f(x:i32)->&'static i32 {pass(&x)} fn pass<U>(u:U)->U{u}", 515 },
        .{ "fn f(mut x:i32)->i32 {let y=pass(&x); x=1; *y} fn pass<U>(u:U)->U{u}", 506 },
        .{ "fn f<T>(x:T)->(T,T) {(x,x)}", 382 },
        .{ "fn f(x:bool)->R {R{b:x,a:1}} struct R{a:i32,b:bool}", 0 },
        .{ "fn f(x:bool)->E {if x {E::A(3)} else {E::B}} enum E{A(i32),B}", 0 },
        .{ "fn f(x:bool)->impl M {x} trait M {} impl M for bool {}", 0 },
        .{ "fn f(x:bool)->(impl M,u8) {(x,0)} trait M {} impl M for bool {}", 0 },
        .{ "fn f(R{b,..}:&R)->i32 {*b} struct R{a:bool,b:i32}", 0 },
        .{ "fn f(x:R)->i32 {let R(_,b)=x; b} struct R(bool,i32);", 0 },
        .{ "fn f(x:&R)->i32 {match x {R{b:y,..}=>*y}} struct R{a:bool,b:i32}", 0 },
        .{ "fn f(x:E)->i32{match x {E::A(a,b)=>a.0+b.0,E::B=>0}} enum E{A(R,R),B} struct R(i32);", 0 },
        .{ "fn f(x:E)->E{match x {E::A(a,_)=>x,E::B=>x}} enum E{A(R,R),B} struct R(i32);", 382 },
        .{ "fn f(x:&E)->i32 {match x {E::A(y)=>*y, E::B=>0}} enum E {A(i32),B}", 0 },
        .{ "fn f(x:&i32)->i32 {*x=3; *x}", 594 },
        .{ "fn f(x:i32)->i32 {let _n=2.5f32; x}", 0 },
        .{ "fn f(x:i32)->i32 {let _p=&x as *const i32; x}", 0 },
        .{ "fn f(x:Own)->Own {let take=move || x; take()} struct Own(i32);", 0 },
        .{ "fn f()->O<&'static i32> {O::N::<&'static i32>} enum O<T>{N,Y(T)}", 0 },
        .{ "fn f(x:Own)->Own {let take=move || x; take(); take()} struct Own(i32);", 382 },
        // The bound that a closure is written for fixes its kind, whatever its body does.
        .{
            "fn f(x:Own)->i32 {let g=only(move || get(&x)); g()+g()} fn only<F:FnOnce()->i32>(g:F)->F{g} fn get(o:&Own)->i32{o.0} struct Own(i32);",
            382,
        },
        .{
            "fn f(x:Own) {let g=on(move || get(&x)); g(); g();} fn on<A:Tuple,F:FnOnce<A>>(g:F)->F{g} fn get(o:&Own){} struct Own(i32);",
            382,
        },
        .{
            "fn f(x:Own) {let g=on(move || get(&x)); g(); g();} fn on<A:Tuple,F:Fn<A>>(g:F)->F{g} fn get(o:&Own){} struct Own(i32);",
            0,
        },
        .{
            "fn f(x:Own)->i32 {let g=many(move || get(&x)); g()+g()} fn many<F:Fn()->i32>(g:F)->F{g} fn get(o:&Own)->i32{o.0} struct Own(i32);",
            0,
        },
        .{ "fn f(t:(i32,i32))->i32 {let add=|x:i32| x+t.1; add(2)}", 0 },
        .{ "fn f(mut x:i32)->i32 {let mut inc=|| {x+=1;}; inc(); x}", 0 },
        .{ "fn f(mut x:i32)->i32 {let get=|| x; x=2; get()}", 506 },
        .{ "fn f(mut x:i32)->i32 {let get=move || x; x=2; get()}", 0 },
    });
}

// The leading space keeps rows with library features from the oracle.
test "rust.flow a loan holds while a live local has it" {
    const items =
        " struct N(i32); impl N{fn put(&mut self,n:i32)->i32{self.0=n;n} fn get(&self)->i32{self.0} fn copy(&mut self,n:&i32)->i32{*n}} fn made<T>(_:T)->K<T>{loop{}} struct K<T>(*mut T);";
    const owned =
        " trait O{type Owned;} struct W<T>(T); struct Own<T>(T,Z); struct Z; impl D for Z{fn release(&mut self){}} impl<T> O for W<T>{type Owned=Own<T>;} enum Cw<'b,B:O>{B(&'b B),O(B::Owned)} fn own<'b,T>(x:T)->Cw<'b,W<T>>{Cw::O(Own(x,Z))}";
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f()->i32 {let mut x=4; let r=&x; x=7; *r}", 506 },
        .{
            "fn f(mut x:N)->i32 {x.put(x.get())} struct N(i32); impl N{fn put(&mut self,n:i32)->i32{self.0=n;n} fn get(&self)->i32{self.0}}",
            0,
        },
        .{ "fn f(mut x:N)->i32 {x.copy(&x.0)} struct N(i32); impl N{fn copy(&mut self,n:&i32)->i32{*n}}", 502 },
        .{ "fn f(x:N)->i32 {let r=&x; both(x,r)} struct N(i32); fn both(_:N,r:&N)->i32{r.0}", 505 },
        .{ "fn f(y:i32)->i32 {let mut x=&y; x=same(&x); *x} fn same<'a>(p:&'a &'a i32)->&'a i32{*p}", 506 },
        .{ "fn f(x:&mut i32,y:&mut i32)->i32 {let mut c=x; let r=&mut *c; c=y; *r=1; *c}", 0 },
        // The end of a value uses what its destructor can look at.
        .{ "fn f(mut x:i32)->i32 {let g=G(&mut x); x=1; x} struct G<'a>(&'a mut i32);", 0 },
        .{
            "fn f(mut x:i32)->i32 {let g=G(&mut x); x=1; x} struct G<'a>(&'a mut i32); impl<'a> D for G<'a>{fn release(&mut self){}}",
            506,
        },
        .{
            "fn f(mut x:i32)->i32 {let g=G(&mut x); take(g); x=1; x} struct G<'a>(&'a mut i32); impl<'a> D for G<'a>{fn release(&mut self){}} fn take(_:G){}",
            0,
        },
        .{
            " fn f(mut x:i32)->i32 {let k=made(&mut x); x=1; x} impl<T> D for K<T>{fn release(&mut self){}}" ++ items,
            506,
        },
        .{
            " fn f(mut x:i32)->i32 {let k=made(&mut x); x=1; x} unsafe impl<#[may_dangle] T> D for K<T>{fn release(&mut self){}}" ++ items,
            0,
        },
        // What it owns can be named by an alias of its arguments.
        .{ " fn f(mut x:i32)->i32 {let c=own(&x); x=1; x}" ++ owned, 0 },
        .{
            " fn f(mut x:i32)->i32 {let c=own(E(&x)); x=1; x} struct E<'a>(&'a i32); impl<'a> D for E<'a>{fn release(&mut self){}}" ++ owned,
            506,
        },
        // Parts of a slice, and fields of elements.
        .{ "fn f(x:&mut [i32])->i32 {match x {[a,..,b]=>{*a=1; *b=2; *a+*b},_=>0}}", 0 },
        .{ "fn f(x:&mut [i32])->i32 {match x {[a,r @ ..]=>{r[0]=1; *a=2; *a},_=>0}}", 0 },
        .{ "fn f(x:&mut [i32])->i32 {match x {[r @ ..,b]=>{r[0]=1; *b=2; *b},_=>0}}", 0 },
        .{ "fn f(x:&mut [(i32,i32);2],i:usize)->i32 {let a=&mut x[i].1; let [(ref mut b,_),_]=*x; *a=2; *b=1; *b}", 0 },
    });
}

// Every row was run through rustc, with `Box` for `Bx`.
test "rust.flow a value that owns ever larger types without end cannot be dropped" {
    const items =
        " #[lang=\"phantom_data\"] struct Ph<T>; #[lang=\"manually_drop\"] struct Md<T>(T); struct Bx<T>(*mut T,Ph<T>); unsafe impl<#[may_dangle] T> D for Bx<T>{fn release(&mut self){}} struct Z; impl D for Z{fn release(&mut self){}} struct V<T>(T); struct F<T>(T,Bx<F<V<T>>>);";
    try sources(false, [_]struct { []const u8, u16 }{
        .{ " fn f(x:F<u8>) {}" ++ items, 320 },
        .{ " fn f<T>(x:F<T>) {}" ++ items, 320 },
        .{ " fn f(x:&F<u8>) {}" ++ items, 0 },
        .{ " fn f(x:*mut F<u8>) {}" ++ items, 0 },
        .{ " fn f(x:Md<F<u8>>) {}" ++ items, 0 },
        .{ " fn f(x:Bx<V<F<u8>>>) {}" ++ items, 320 },
        // What holds one, with parameters and without.
        .{ " fn f(x:Rr) {} struct Rr(Ss); struct Ss(F<u8>);" ++ items, 320 },
        .{ " fn f(x:Rr<u8>) {} struct Rr<T>(Ss<T>); struct Ss<T>(Bx<F<T>>);" ++ items, 320 },
        // Aa circle of two, through a lifetime, and through what has a destructor that uses its argument.
        .{ " fn f(x:Aa<u8>) {} struct Aa<T>(Bx<Bb<T>>); struct Bb<T>(Bx<Aa<(T,)>>);" ++ items, 320 },
        .{ " fn f(x:Aa<'static,u8>) {} struct Aa<'a,T:'a>(&'a T,Bx<Aa<'a,&'a T>>);" ++ items, 320 },
        .{
            " fn f(x:Aa<u8>) {} struct Aa<T>(T,Bx<Dr<Aa<(T,)>>>); struct Dr<T>(T); impl<T> D for Dr<T>{fn release(&mut self){}}" ++ items,
            320,
        },
        .{ " fn f(x:Aa<u8>) {} struct Aa<T>(T,Bx<Aa<fn(T)>>);" ++ items, 320 },
        // The circles that end.
        .{ " fn f(x:Aa<u8>) {} struct Aa<T>(T,Bx<Aa<T>>);" ++ items, 0 },
        .{ " fn f(x:Aa<u8>) {} struct Aa<T>(T,Bx<Aa<V<u8>>>);" ++ items, 0 },
        .{ " fn f(x:Aa<u8,u16>) {} struct Aa<T,U>(T,U,Bx<Aa<U,T>>);" ++ items, 0 },
        .{ " fn f(x:Aa<u8,u16>) {} struct Aa<T,U>(T,U,Bx<Aa<U,V<u8>>>);" ++ items, 0 },
        // Not owned.
        .{ " fn f(x:Aa<u8>) {} struct Aa<T>(T,Z,*const Aa<V<T>>);" ++ items, 0 },
        .{ " fn f(x:Aa<u8>) {} struct Aa<T>(T,Z,fn(Aa<V<T>>));" ++ items, 0 },
    });
}

// Every row was run through rustc.
test "rust.flow a refused borrow names what holds it: a destructor, a closure or the function" {
    const items =
        " struct G<'a>(&'a mut i32); impl<'a> D for G<'a>{fn release(&mut self){}} struct N<'a>(&'a mut i32); struct O<T>(T); impl<T> D for O<T>{fn release(&mut self){}} fn st<F:Fn()->i32+'static>(_:F){}";
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f<'a>(s:G<'a>)->&'a mut i32 {&mut *s.0}" ++ items, 713 },
        .{ "fn f<'a>(s:N<'a>)->&'a mut i32 {&mut *s.0}" ++ items, 0 },
        .{ "fn f<'a>(s:N<'a>)->&'a &'a mut i32 {&s.0}" ++ items, 515 },
        .{ "fn f(s:O<i32>)->&'static i32 {&s.0}" ++ items, 713 },
        .{ "fn f()->i32 {let r; {let t=O(1); r=&t.0;} *r}" ++ items, 713 },
        .{ "fn f()->i32 {let r; {let t=O(1); r=&t;} r.0}" ++ items, 597 },
        .{ "fn f<'a>(x:i32)->impl Fn()->i32+'a {||x}" ++ items, 373 },
        .{ "fn f(x:i32) {st(||x)}" ++ items, 373 },
        .{ "fn f(x:i32) {let c=||x; st(c)}" ++ items, 373 },
        .{ "fn f(x:i32)->i32 {let r; {let y=x; r=||y;} r()}" ++ items, 597 },
        .{ "fn f(x:&mut i32) {let mut a=||*x=1; let mut b=||*x=2; a(); b();}" ++ items, 524 },
        .{ "fn f(x:&mut i32) {let a=&mut *x; let mut b=||*x=2; *a=1; b();}" ++ items, 500 },
        .{ "fn f(x:&mut i32)->i32 {let a=&*x; let mut b=||*x=2; b(); *a}" ++ items, 500 },
        .{ "fn f(x:&mut i32) {let mut b=||*x=2; let a=&*x; b();}" ++ items, 501 },
        .{ "fn f(x:&mut i32) {let mut b=||*x=2; let a=&mut *x; b();}" ++ items, 501 },
        .{ "fn f(mut x:i32) {let mut a=||x=1; let mut b=||x=2; a(); b();}" ++ items, 499 },
        .{ "fn f(mut x:&mut i32) {let mut a=||*x=1; let mut b=||*x=2; a(); b();}" ++ items, 499 },
        .{ "fn f(x:&mut &mut i32) {let mut a=||**x=1; let mut b=||**x=2; a(); b();}" ++ items, 524 },
        .{ "fn f(x:&mut i32) {let mut a=||{let mut c=||*x=1; c()}; let mut b=||*x=2; a(); b();}" ++ items, 524 },
    });
}

test "rust.flow a body with hundreds of loans has the first conflict of all" {
    // What rustc 1.102 says of each.
    @setEvalBranchQuota(20_000);
    const one = " {let n=&mut x; *n=2; look(&y);}";
    const many = comptime many: {
        var text: []const u8 = "";
        for (0..100) |_| text = text ++ one;
        break :many text;
    };
    const items = " fn look<T>(x:&T){} struct P(u8); impl P{fn put(&mut self,x:u8){} fn get(&self)->u8{self.0}}";
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f(){let mut x=1u8; let y=2u8;" ++ many ++ " x=3;}" ++ items, 0 },
        .{ "fn f(){let mut x=1u8; let mut y=2u8; let r=&y;" ++ many ++ " y=3; look(r);}" ++ items, 506 },
        .{ "fn f(){let mut x=1u8; let y=2u8;" ++ many ++ " let r=&mut x; let s=&x; look(r); look(s);}" ++ items, 502 },
        // A late two-phase loan and what holds an early one.
        .{
            "fn f(){let mut x=1u8; let y=2u8; let mut p=P(1); let r=&p;" ++ many ++ " p.put(1); look(r);}" ++ items,
            502,
        },
        .{
            "fn f(){let mut x=1u8; let y=2u8; let mut p=P(1); let r=&p;" ++
                many ++
                " look(r); p.put(p.get());}" ++
                items,
            0,
        },
        // The later loan has the earlier conflict, and the other way around.
        .{
            "fn f(){let mut x=1u8; let mut y=2u8; let r=&y;" ++
                many ++
                " let s=&mut x; let u=&mut x; look(s); look(u); y=3; look(r);}" ++
                items,
            499,
        },
        .{
            "fn f(){let mut x=1u8; let mut y=2u8; let r=&y;" ++
                many ++
                " y=3; look(r); let s=&mut x; let u=&mut x; look(s); look(u);}" ++
                items,
            506,
        },
    });
}

test "rust.flow a body twice as long costs twice as much" {
    // What a template engine writes: each part has temporaries, loops and exits to the same few blocks.
    const part =
        " {let s=w.wrap(&x.a); if let O::Y(b)=w.put(&s) {return O::Y(b);} if x.on {if let O::Y(b)=w.put(&x.a) {return O::Y(b);}} else if let O::Y(ref y)=x.o {let k=w.wrap(y); if let O::Y(b)=w.put(&k) {return O::Y(b);}} while x.on {let k=w.wrap(&x.a); if let O::Y(b)=w.put(&k) {return O::Y(b);}}}";
    const head = "fn f(x:&V,w:&mut W)->O<B> {";
    const tail =
        " O::N} struct B(i32); impl D for B{fn release(&mut self){}} struct V{a:B,on:bool,o:O<B>} enum O<T>{N,Y(T)} struct W; impl W{fn wrap(&self,x:&B)->B{B(x.0)} fn put(&mut self,x:&B)->O<B>{O::N}}";
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const audit = @import("../flow/drops/audit.zig");
    const most = audit.most;
    audit.most = 0;
    defer audit.most = most;
    // The first run pays for what a run does once, such as the translation of this program to another processor.
    var cost: [4]u64 = undefined;
    for (&cost, [_]usize{ 40, 100, 200, 400 }) |*c, n| {
        var text: ArrayList(u8) = .empty;
        try text.appendSlice(arena.allocator(), head);
        for (0..n) |_| try text.appendSlice(arena.allocator(), part);
        try text.appendSlice(arena.allocator(), tail);
        const meter: Meter = .start(.thread);
        try sources(false, [_]struct { []const u8, u16 }{.{ text.items, 0 }});
        c.* = meter.spent();
    }
    try audit.expect(.{ .states = cost.len });
    if (cost[0] == 0) return error.SkipZigTest;
    // The differences leave out what every run costs.
    errdefer debug.print("instructions for 100, 200 and 400 parts: {any}\n", .{cost[1..]});
    try t.expect(10 * (cost[3] -| cost[2]) <= 23 * (cost[2] -| cost[1]));
}

test "rust.flow a closure follows references and a cast borrows again" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f(r:&mut i32)->i32 {let a=r as &mut i32; *a=1; *r}", 0 },
        .{ "fn f(r:&mut i32)->i32 {let a=r as &mut i32; *r=2; *a}", 506 },
        .{
            "fn f(x:&mut Sv) {let mut c=||x.m(); c(); c(); x.m();} struct Sv{n:i32} impl Sv{fn m(&mut self){self.n=1;}}",
            0,
        },
        .{
            "fn f(x:&mut Sv) {let mut c=move||x.m(); c(); c();} struct Sv{n:i32} impl Sv{fn m(&mut self){self.n=1;}}",
            0,
        },
        .{
            "fn f(x:&mut Pr) {let mut c=||x.a.m(); x.b.m(); c();} struct Pr{a:Sv,b:Sv} struct Sv{n:i32} impl Sv{fn m(&mut self){self.n=1;}}",
            0,
        },
        .{ "fn g(_:&mut *mut i32){} fn f(r:&mut i32){let _=||g(&mut (r as *mut i32)); *r=1;}", 0 },
        .{ "fn f(r:&mut i32){let c=||r as *const i32; c(); *r=1;}", 0 },
        .{ "fn f<'a>(r:&'a mut [u8;3])->impl FnMut()->*mut u8+'a{move||r as *mut [u8;3] as *mut u8}", 0 },
        .{ "fn f<'a>(r:&'a [u8;3])->impl Fn()->*const u8+'a{||r as *const u8}", 0 },
        .{ "fn f<'a>(r:&'a mut i32)->impl FnMut()->*mut i32+'a{||r as *mut i32}", 0 },
        .{ "fn f(r:&mut [u8;3]){let mut c=||r as *mut [u8;3] as *mut u8; r[0]=1; c();}", 506 },
    });
}

// Every row was run through rustc.
test "rust.flow a place starts at the value that a coercion made" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f(a:&mut [i32;2])->&mut i32 {&mut (a as &mut [i32])[0]}", 0 },
        .{ "fn f<const N:usize>(a:&mut [i32;N])->&mut i32 {let r=&mut (a as &mut [i32])[0]; r}", 0 },
        .{ "fn f(a:&mut [i32;2])->i32 {let r=&mut (a as &mut [i32])[0]; a[1]=2; *r}", 506 },
        .{ "fn f(a:&mut [i32;2])->i32 {(a as &mut [i32])[0]=1; a[1]=2; a[0]}", 0 },
        .{
            "fn f<'a>(a:&'a mut Sv)->&'a mut (dyn Tr+'a) {&mut *(a as &mut dyn Tr)} trait Tr{} struct Sv; impl Tr for Sv{}",
            0,
        },
        .{
            "fn f(x:i32)->i32 {let r=&*g(x); *r} struct G(i32); fn g(x:i32)->G{G(x)} impl D for G{fn release(&mut self){}} impl Deref for G{type Target=i32; fn deref(&self)->&i32{&self.0}}",
            0,
        },
        .{ "fn f()->&'static mut [i32] {let mut a=[1,2]; &mut *(&mut a as &mut [i32])}", 515 },
    });
}

// Every row was run through rustc.
test "rust.flow a closure that indexes a captured slice reads its length from the capture" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f(s:&[i32],i:usize)->i32 {let c=|i:usize|s[i]; c(i)}", 0 },
        .{ "fn f(s:&mut [i32]) {let mut c=|i:usize|{s[i]=1;}; c(0); c(1); s[0]=2;}", 0 },
        .{ "fn f(s:&mut [i32]) {let mut c=|i:usize|{s[i]=1;}; s[0]=2; c(1);}", 503 },
        .{ "fn f(s:&mut [i32]) {let mut c=move|i:usize|{s[i]=1;}; c(0); c(1);}", 0 },
        .{
            "fn f(p:&mut Pr<'_>)->i32 {let mut c=|i:usize|{p.a[i]=1;}; p.b=2; c(1); p.b} struct Pr<'a>{a:&'a mut [i32],b:i32}",
            0,
        },
        .{ "fn f(s:&[i32])->i32 {let c=||{let d=|i:usize|s[i]; d(0)+d(1)}; c()}", 0 },
        .{ "fn f(s:&[i32])->i32 {let c=||match *s {[a,..,b]=>a+b,_=>0}; c()}", 0 },
        // The slice is the last field behind the pointer.
        .{ "fn f(s:&W,i:usize)->i32 {s.b.c[i]} struct W{a:i32,b:V} struct V{c:[i32]}", 0 },
        .{ "fn f(s:&W)->i32 {match s.b {[a,..,b]=>a+b,_=>0}} struct W{a:i32,b:[i32]}", 0 },
        .{ "fn f(s:&mut W) {let r=&mut s.b[0]; s.b[1]=2; *r=1;} struct W{a:i32,b:[i32]}", 506 },
        .{ "fn f(s:&mut [i32]) {let r=&mut s[0]; s[1]=2; *r=1;}", 506 },
        .{ "fn f(s:&mut W) {let r=&mut s.a; s.b[1]=2; *r=1;} struct W{a:i32,b:[i32]}", 0 },
        .{ "fn f(s:&mut W)->i32 {let r=&mut s.a; let x=s.b[1]; *r=1; x} struct W{a:i32,b:[i32]}", 0 },
        .{
            "fn f(s:&mut W)->i32 {let r=&mut s.a; let x=match s.b {[x,..]=>x,_=>0}; *r=1; x} struct W{a:i32,b:[i32]}",
            0,
        },
        .{ "fn f(s:&mut W) {let r=&mut s.b; s.b[1]=2; r[0]=1;} struct W{a:i32,b:[i32]}", 503 },
        .{
            "fn f(s:&mut W)->i32 {let r=&mut s.b[0]; let x=match s.b {[]=>0,_=>1}; *r=1; x} struct W{a:i32,b:[i32]}",
            0,
        },
        .{ "fn f(s:&mut [i32])->i32 {let r=&mut s[0]; let x=match *s {[]=>0,_=>1}; *r=1; x}", 0 },
        .{ "fn f(s:&mut [i32]) {let r=&mut *s; let x=match *s {[]=>0,_=>1}; r[0]=1;}", 503 },
        .{ "fn f(s:&mut [i32]) {let r=&mut s[0]; let x=match *s {[_,..]=>0,_=>1}; *r=1;}", 0 },
        .{ "fn f(s:&mut [i32]) {let r=&mut s[0]; let x=match *s {[1,..]=>0,_=>1}; *r=1;}", 503 },
        .{ "fn f(s:&mut [i32]) {let r=&mut s[0]; let x=match *s {[a,..]=>a,_=>1}; *r=1;}", 503 },
        .{ "fn f(s:&mut [i32]) {let r=&mut s[0]; let []=*s else {return}; *r=1;}", 0 },
        .{ "fn f(s:&mut [i32]) {let r=&mut s[0]; let x=match &*s {[]=>0,_=>1}; *r=1;}", 502 },
        .{ "fn f(s:&mut [i32]) {if let [a,..]=s {let x=match *s {[]=>0,_=>1}; *a=1;}}", 0 },
        .{ "fn f(s:&W)->i32 {let c=|i:usize|s.b[i]+s.a; c(0)} struct W{a:i32,b:[i32]}", 0 },
        .{ "fn f(s:&mut W)->i32 {let mut c=|i:usize|{s.b[i]=1;}; s.a=2; c(1); s.a} struct W{a:i32,b:[i32]}", 0 },
    });
}

// Every row was run through rustc, with `Copy` for `C` and impls of `Clone`.
test "rust.flow a reference to a field of a packed type needs an alignment that the packing keeps" {
    const st =
        " #[repr(packed)] struct P<T:C,const N:usize>{a:u8,b:u32,c:[u8;4],d:T,e:[u8;N],g:(),h:[u32;0],i:&'static u32} #[repr(packed(2))] struct Q{a:u16,b:u32,c:(u8,u16)} struct In{p:Q} #[repr(packed)] struct Sl{s:[u8]} #[repr(packed)] struct Wi{s:[u16]}";
    // Every verdict is rustc's.
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f<T:C,const N:usize>(p:&P<T,N>){&p.a; &p.c; &p.g; &*p.i; &p;}" ++ st, 0 },
        .{ "fn f<T:C,const N:usize>(p:&P<T,N>){&p.b;}" ++ st, 793 },
        .{ "fn f<T:C,const N:usize>(p:&P<T,N>){&p.d;}" ++ st, 793 },
        .{ "fn f<T:C,const N:usize>(p:&P<T,N>){&p.e;}" ++ st, 793 },
        .{ "fn f<T:C,const N:usize>(p:&P<T,N>){&p.h;}" ++ st, 793 },
        .{ "fn f(q:&Q){&q.a; &q.c;}" ++ st, 0 },
        .{ "fn f(q:&mut Q){&mut q.b;}" ++ st, 793 },
        .{ "fn f(q:&In){&q.p.b;}" ++ st, 793 },
        .{ "fn f(q:&In){&q.p; &q.p.a;}" ++ st, 0 },
        .{ "fn f(q:&Sl){&q.s;}" ++ st, 0 },
        .{ "fn f(q:&Wi){&q.s;}" ++ st, 793 },
        .{ "fn f(q:&Q)->*const u32{&raw const q.b}" ++ st, 0 },
        .{ "fn f(q:&Q){let Q{b,..}=q;}" ++ st, 793 },
        .{ "fn f(q:&mut Q){let Q{b,..}=*q; q.b=b; match q.b{1=>{},_=>{}}}" ++ st, 0 },
        .{ "fn f(q:Q){let c=||{let x=q.b;};}" ++ st, 0 },
        .{ "fn f(q:Q){let c=||{let x=&q.b;};}" ++ st, 793 },
    });
}

test "rust.flow a transmute has two types of one size whatever the parameters are" {
    const st =
        " #[rustc_intrinsic] unsafe fn transmute<A,B>(a:A)->B; struct W<T>(T); struct Dy<T:?S>(u8,T); enum O<T>{N,S(T)} trait Tr{type A;}";
    // Every verdict is rustc's.
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f<T>(x:T)->T{unsafe{transmute(x)}}" ++ st, 0 },
        .{ "fn f<T>(x:T)->W<T>{unsafe{transmute(x)}}" ++ st, 512 },
        .{ "fn f<T>(x:*const T)->usize{unsafe{transmute(x)}}" ++ st, 0 },
        .{ "fn f<T:?S>(x:*const T)->usize{unsafe{transmute(x)}}" ++ st, 512 },
        .{ "fn f<T:?S>(x:*const T)->*const W<u8>{unsafe{transmute(x)}}" ++ st, 512 },
        .{ "fn f<T:?S>(x:&T)->*const T{unsafe{transmute(x)}}" ++ st, 0 },
        .{ "fn f<'a,T:?S>(x:&'a T)->&'a Dy<T>{unsafe{transmute(x)}}" ++ st, 0 },
        .{ "fn f<T>(x:O<&T>)->usize{unsafe{transmute(x)}}" ++ st, 0 },
        .{ "fn f<'a,T:?S>(x:O<&'a T>)->&'a T{unsafe{transmute(x)}}" ++ st, 0 },
        .{ "fn f<T:Tr>(x:T::A)->T::A{unsafe{transmute(x)}}" ++ st, 0 },
        .{ "fn f<T:Tr>(x:&T::A)->usize{unsafe{transmute(x)}}" ++ st, 0 },
        .{ "fn f<const N:usize>(x:[u8;N])->[i8;N]{unsafe{transmute(x)}}" ++ st, 512 },
        .{ "fn f(x:u32)->[u8;4]{unsafe{transmute(x)}}" ++ st, 0 },
        .{ "fn f(x:u32)->u64{unsafe{transmute(x)}}" ++ st, 512 },
        .{ "fn f<T>(x:T)->u8{unsafe{transmute(x)}}" ++ st, 512 },
        .{ "fn f<T>(x:(T,T))->[T;2]{unsafe{transmute(x)}}" ++ st, 512 },
        .{ "fn f(x:fn())->usize{unsafe{transmute(x)}}" ++ st, 0 },
    });
}

test "rust.flow a copy needs the lifetimes that its impl of Copy asks for" {
    const st = " struct Y<'a>(&'a i32); impl C for Y<'static>{}";
    const nr = " struct N<'a,K>(&'a K); impl<'a,K:'a> C for N<'a,K>{}";
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f<'a,K>(x:N<'a,K>)->(N<'a,K>,N<'a,K>) {(x,x)}" ++ nr, 0 },
        .{ "fn f<'a,K>(x:&(N<'a,K>,i32))->[(N<'a,K>,i32);2] {let y=*x; [y;2]}" ++ nr, 0 },
        .{ "fn f<'a>(x:N<'a,&'a i32>)->&'a i32 {let c=move||x; *c().0; *c().0}" ++ nr, 0 },
        .{ "fn f<K>(k:K) {let x=N(&k); let y=x; h(k); h(y);} fn h<T>(t:T){}" ++ nr, 505 },
        .{ "fn f(x:Y<'static>)->(Y<'static>,Y<'static>) {(x,x)}" ++ st, 0 },
        .{ "fn f<'a>(x:Y<'a>)->(Y<'a>,Y<'a>) {(x,x)}" ++ st, 1 },
        .{ "fn f<'a>(x:Y<'a>) {x; x;}" ++ st, 1 },
        .{ "fn f(n:i32)->i32 {let x=Y(&n); let y=x; *y.0}" ++ st, 597 },
        .{ "fn f<'a>(x:(Y<'a>,i32))->i32 {let y=x; y.1}" ++ st, 1 },
        .{ "fn f<'a>(x:&'a i32)->[Y<'a>;2] {[Y(x);2]}" ++ st, 1 },
        .{ "fn f<'a>(x:&'a i32)->[Y<'a>;1] {[Y(x);1]}" ++ st, 0 },
        .{ "fn f<'a>(x:&'a i32)->Y<'a> {h(Y(x))} fn h<'a>(x:Y<'a>)->Y<'a>{Y(x.0)}" ++ st, 0 },
    });
}

// Every row was run through rustc, in edition 2024.
test "rust.flow a live opaque value keeps only the lifetime that it declares" {
    const r =
        " struct R{n:i32} trait P{} impl P for i32{} fn h<T>(_:T){} impl R{fn both<'a>(&self,a:&'a i32)->impl P+'a{*a} fn stat(&self)->impl P+'static{1} fn none(&self)->impl P{1}}";
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f(r:&mut R,a:&i32) {let t=r.both(a); r.n=3; h(t);}" ++ r, 0 },
        .{ "fn f(r:&mut R) {let t=r.stat(); r.n=3; h(t);}" ++ r, 0 },
        .{ "fn f(r:&mut R) {let t=r.none(); r.n=3; h(t);}" ++ r, 506 },
        .{ "fn f(r:&R) {let mut a=1; let t=r.both(&a); a=3; h(t);}" ++ r, 506 },
        .{ "fn f() {let mut a=1; let t=g(&a); a=3; h(t);} fn g<T>(t:T)->impl P{1}" ++ r, 506 },
        .{
            "fn f<'b>(b:&'b i32) {let mut a=1; let t=g(&a,b); a=3; h(t);} fn g<'b,T:'b>(t:T,b:&'b i32)->impl P+'b{1}" ++
                r,
            506,
        },
        .{
            "fn f(b:&i32) {let mut a=1; let t=g(&a,b); a=3; h(t);} fn g<'b,T>(t:T,b:&'b i32)->impl P+use<'b,T>{1}" ++ r,
            506,
        },
        .{
            "fn f(b:&i32) {let mut a=1; let t=g(b,&a); a=3; h(t);} fn g<'a>(b:&i32,a:&'a i32)->impl P+use<'a>{1}" ++ r,
            506,
        },
        .{
            "fn f(b:&i32) {let mut a=1; let t=g(&a,b); a=3; h(t);} fn g<'a>(b:&i32,a:&'a i32)->impl P+use<'a>{1}" ++ r,
            0,
        },
        .{
            "fn f<'s>(s:&'s i32)->i32 {match (H{s}).o() {O::S(t)=>{h(t); 1},_=>0}} enum O<T>{S(T),N} struct H<'s>{s:&'s i32} impl<'s> H<'s>{fn o(&self)->O<impl P+'s>{O::S(*self.s)}}" ++ r,
            0,
        },
        .{
            "fn f<'s>(s:&'s i32)->i32 {let t=(H{s:&v()}).o(); h(t); 1} fn v()->i32{1} struct H<'s>{s:&'s i32} impl<'s> H<'s>{fn o(&self)->impl P+'s{*self.s}}" ++ r,
            716,
        },
        .{
            "fn f<'s>(s:&'s i32)->i32 {let t=(H{s}).o(); h(t); 1} struct H<'s>{s:&'s i32} impl<'s> H<'s>{fn o(&self)->impl P+'s{*self.s}}" ++ r,
            0,
        },
    });
}

// Every row was run through rustc.
test "rust.flow a closure hands a lifetime that a generic type owes to the body around it" {
    const n =
        " struct N<'a,K>(&'a K); impl<'a,K> N<'a,K>{fn kv(&self)->&'a K{self.0}} fn go<X,R,F:Fn(&X)->R>(x:&X,f:F)->R{f(x)} fn keep<T:'static>(_:&T){}";
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f<'a,K>(n:&N<'a,K>)->&'a K {go(n,|x| x.kv())}" ++ n, 0 },
        .{ "fn f<'a,K>(n:&N<'a,K>)->&'a K {go(n,|x| go(x,|y| y.kv()))}" ++ n, 0 },
        .{ "fn f<'a,K:It>(n:&N<'a,K::O>)->&'a K::O {go(n,|x| x.kv())} trait It{type O;}" ++ n, 0 },
        .{ "fn f<K:It+'static>(k:&K::O) {go(k,|x| keep(x))} trait It{type O;}" ++ n, 0 },
        .{ "fn f<K:It>(k:&K::O) where K::O:'static {go(k,|x| keep(x))} trait It{type O;}" ++ n, 0 },
        .{
            "fn f<'a,T,F:FnMut(&'a T)->i32>(s:&'a [T],mut f:F)->bool {by(s,|k| f(k))} fn by<'a,T,F:FnMut(&'a T)->i32>(s:&'a [T],mut f:F)->bool{f(&s[0])==0} fn m(x:&[(i32,i32)])->bool{f(x,|p| p.0)}" ++ n,
            0,
        },
        .{ "fn f<'a,T,F:FnMut(&'a T)>(s:&'a T,mut f:F) {let mut g=|k| f(k); g(s)}" ++ n, 0 },
        .{ "fn f<K:'static>(k:&K) {go(k,|x| keep(x))}" ++ n, 0 },
        .{ "fn f<K>(k:&K) {go(k,|x| keep(x))}" ++ n, 1 },
        .{ "fn f<K>(k:&K) {go(k,|x| go(x,|y| keep(y)))}" ++ n, 1 },
        .{ "fn f<K:It>(k:&K::O) {go(k,|x| keep(x))} trait It{type O;}" ++ n, 1 },
    });
    const w = " struct W<T>(T); fn map<X,Y,F:for<'x> FnOnce(&'x mut X)->&'x mut Y>(x:&mut X,f:F)->&mut Y{f(x)}";
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f<T>(x:&mut W<T>)->&mut T {map(x,|y| &mut y.0)}" ++ w, 0 },
        .{ "fn f<T>(x:&mut W<T>)->&mut T {map(x,g)} fn g<T>(x:&mut W<T>)->&mut T{&mut x.0}" ++ w, 0 },
        .{ "fn f<T>(x:&mut W<T>)->&'static mut T {map(x,|y| &mut y.0)}" ++ w, 1 },
        .{
            "fn f<'a,R:It>(o:&'a mut u8,r:R)->R::O<'a> {R::O::of(o)} trait It{type S; type O<'a>:Of<&'a mut u8,Self::S>;} trait Of<A,S>:By<S>{fn of(a:A)->Self;} trait By<S>{fn by(s:S)->Self;}" ++ w,
            0,
        },
        .{
            "fn f<'a,R:It>(o:&'a mut u8,s:R::S)->R::O<'a> {R::O::by(s)} trait It{type S; type O<'a>:Of<&'a mut u8,Self::S>;} trait Of<A,S>:By<S>{fn of(a:A)->Self;} trait By<S>{fn by(s:S)->Self;}" ++ w,
            0,
        },
        .{
            "fn f<'a,R,V>(o:&'a mut V,r:R)-><R::S as Re<&'a mut V>>::T where R:Tr<S:Re<&'a mut V>> {if true{return Fr::fr(r.s());} Tr::of(o)} trait Tr:Fr<Self::S>{type O; type S; fn of(o:Self::O)->Self; fn s(self)->Self::S;} trait Fr<S>{fn fr(s:S)->Self;} trait Re<O>{type T:Tr<O=O,S=Self>;}" ++ w,
            0,
        },
    });
}

// Every row was run through rustc.
test "rust.flow an object or fn pointer inside a binder names its lifetimes" {
    const h = " fn h<T>(_:T){} trait W<'a>{fn g(&self)->&'a i32;}";
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f<I:for<'x> Fn(&'x i32)->&'x (dyn W<'x>+'x)>(i:I) {let v=1; h(i(&v));}" ++ h, 0 },
        .{ "fn f<I:for<'x> Fn(&'x i32)->&'x (dyn W<'x>+'x)>(i:I) {let t; {let v=1; t=i(&v).g();} h(t);}" ++ h, 597 },
        .{ "fn f(i:for<'x> fn(&'x i32)->fn(&i32)->&'x i32) {let v=1; let t; {let w=2; t=i(&v)(&w);} h(t);}" ++ h, 0 },
        .{ "fn f(i:for<'x> fn(&'x i32)->fn(&i32)->&'x i32) {let w=1; let t; {let v=2; t=i(&v)(&w);} h(t);}" ++ h, 597 },
    });
}

// Every row was run through rustc.
test "rust.flow a default method knows that Self has the trait" {
    const n = " struct By<'a,T>(&'a mut T); impl<T:J> J for By<'_,T>{type I=T::I;} fn g<T:J>(t:T)->T::I{loop{}}";
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "trait J{type I; fn f(&mut self)->Self::I where Self:S {g(By(self))}}" ++ n, 0 },
        .{ "trait J{type I; fn f<'a>(&'a mut self)->By<'a,Self> where Self:S {let i=g(By(self)); By(self)}}" ++ n, 0 },
        .{ "trait J{type I; fn f<'a>(&mut self,o:&'a mut u8)->By<'a,Self> where Self:S {By(self)}}" ++ n, 1 },
    });
}

// Every row was run through rustc.
test "rust.flow the value written in the type of an object hides the one of a supertrait" {
    const n =
        " trait It{type I; fn nx(&mut self)->Self::I;} trait M<'a>:It<I=&'a mut u8>{} struct E<'a>(&'a u8); impl<'a> It for E<'a>{type I=&'a mut u8; fn nx(&mut self)->Self::I{loop{}}} impl<'a> M<'a> for E<'a>{}";
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f<'a>(s:&mut (dyn M<'a,I=&'a mut u8>+'a))->&'a mut u8 {s.nx()}" ++ n, 0 },
        .{ "fn f<'a>(s:&mut (dyn M<'a>+'a))->&'a mut u8 {s.nx()}" ++ n, 0 },
        .{ "fn f<'a,'b>(s:&mut (dyn M<'a,I=&'b mut u8>+'a))->&'b mut u8 {s.nx()}" ++ n, 0 },
        .{ "fn f<'a,'b>(s:&mut (dyn M<'a,I=&'b mut u8>+'a))->&'a mut u8 {s.nx()}" ++ n, 1 },
        .{ "fn f<'a,'b>(s:&'b mut E<'a>)->&'b mut (dyn M<'a,I=&'a mut u8>+'b) {s}" ++ n, 0 },
        .{ "fn f<'a,'b>(s:&'b mut E<'a>)->&'b mut (dyn M<'a,I=&'b mut u8>+'b) {s}" ++ n, 1 },
    });
}

// Every row was run through rustc.
test "rust.flow an auto trait can rest on a bound that names no lifetime" {
    const n =
        " auto trait Au{} trait Al{} struct G; impl Al for G{} impl<'a> Al for &'a u8{} struct Bx<T,A>(T,A); impl<T:Au,A:Al+Au> Au for Bx<T,A>{} fn need<'a,T:Au>(t:T,o:&'a u8)->&'a u8{o}";
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f<'a>(b:Bx<&'a u8,G>,o:&'a u8)->&'a u8 {need(b,o)}" ++ n, 0 },
        .{ "fn f<'a,'b>(b:Bx<&'a u8,G>,o:&'b u8)->&'a u8 {need(b,o)}" ++ n, 1 },
    });
}

// Every row was run through rustc.
test "rust.flow what a goal without lifetimes rests on is proved with it" {
    const n =
        " trait Tr{} struct W<T>(T); struct V<T>(T); impl Tr for &'static u8{} impl<'a> Tr for &'a u16{} impl<T:'static> Tr for W<T> where &'static T:Tr{} impl<T> Tr for V<T> where for<'a> &'a T:Tr{} trait Ex<T>{} struct E; impl<T:Tr> Ex<T> for E{} fn need<T:Tr>(t:T){} fn ex<E:Ex<T>,T>(e:E,t:T){}";
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f(a:W<u8>) {need(a)}" ++ n, 0 },
        .{ "fn f(a:W<u8>) {ex(E,a)}" ++ n, 0 },
        .{ "fn f(a:V<u16>) {ex(E,a)}" ++ n, 0 },
    });
    try sources(false, [_]struct { void, []const u8, u16 }{
        .{ {}, "fn f(a:V<u8>) {need(a)}" ++ n, 277 },
        .{ {}, "fn f(a:V<u8>) {ex(E,a)}" ++ n, 277 },
    });
}

// Every row was run through rustc.
test "rust.flow a closure's bound waits for the type that only the expected result says" {
    const items =
        " trait Yk<'a>{type Out;} struct Ca<'a>(&'a u8); struct Cb; impl<'a> Yk<'a> for Ca<'static>{type Out=Ca<'a>;} impl<'a> Yk<'a> for Cb{type Out=&'a u8;} struct Yo<Y,C>(Y,C); trait De{type Tg;} struct Bx; impl De for Bx{type Tg=u8;}" ++
        " fn att<Y:for<'a> Yk<'a>,C:De,F:for<'d> FnOnce(&'d <C as De>::Tg)-><Y as Yk<'d>>::Out>(c:C,f:F)->Yo<Y,C>{loop{}} fn def<T>()->T{loop{}}";
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f(b:Bx)->Yo<Ca<'static>,Bx> {let y=att(b,|t|Ca(t)); let v=def(); if v {loop{}} y}" ++ items, 0 },
        .{ "fn f(b:Bx)->Yo<Cb,Bx> {let y=att(b,|t|t); let v=def(); if v {loop{}} y}" ++ items, 0 },
    });
    try sources(false, [_]struct { void, []const u8, u16 }{
        .{ {}, "fn f(b:Bx)->Yo<Ca<'static>,Bx> {let y=att(b,|t|t); let v=def(); if v {loop{}} y}" ++ items, 271 },
    });
}

// Every row was run through rustc.
test "rust.flow a bound about a parameter's type is not asked for a type without one" {
    const big = comptime big: {
        var text: []const u8 = "E";
        for (0..30) |_| text = "U<" ++ text ++ ">";
        break :big text;
    };
    const items =
        " struct E; struct U<A>(A); trait Pa{type K;} trait Nat{} trait Mul<K>{type O;} trait Le{type L;} impl Nat for E{} impl<A:Nat> Nat for U<A>{} impl<A:Nat,K> Mul<K> for U<A>{type O=Self;}" ++
        " impl Le for E{type L=E;} impl<A:Nat+Le> Le for U<A> {type L=U<A::L>;} fn need<T:Nat>(){} fn put<T:Nat>(_:T)->T{loop{}}";
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f<P:Pa>() where <" ++ big ++ " as Mul<P::K>>::O:Nat+Le {need::<" ++ big ++ ">()}" ++ items, 0 },
        .{
            "fn f<P:Pa>(x:<" ++
                big ++
                " as Le>::L) where <" ++
                big ++
                " as Mul<P::K>>::O:Nat+Le, <<" ++
                big ++
                " as Mul<P::K>>::O as Mul<P::K>>::O:Nat {put(x);}" ++
                items,
            0,
        },
        // Here only the bound says it.
        .{ "fn f<P:Pa<K=W>>() where P::K:Nat {need::<W>()} struct W;" ++ items, 0 },
        .{ "fn f<P>(x:<E as Le>::L)->*const P where E:Le<L=*const P> {x}" ++ items, 0 },
    });
    try sources(false, [_]struct { void, []const u8, u16 }{
        .{ {}, "fn f<P:Pa>() where P::K:Nat {need::<W>()} struct W;" ++ items, 277 },
        // What a bound says of an associated type hides the impl's value.
        .{ {}, "fn f(x:<E as Le>::L)->E where E:Le<L=W> {x} struct W;" ++ items, 308 },
        .{ {}, "fn f(x:E)-><E as Le>::L where E:Le<L=W> {x} struct W;" ++ items, 308 },
    });
}

// Every row was run through rustc.
test "rust.flow types that hold each other are proved once" {
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    // Without the answers under an open goal, the paths between them are more than any limit.
    var many: ArrayList(u8) = .empty;
    try many.appendSlice(
        a,
        " auto trait Au{} trait Cl{} struct N; impl !Au for N{} struct P<T>(*const T); fn need<T:Au>(){}",
    );
    for ("TU") |kind| {
        for (0..14) |i| {
            try many.print(a, " struct {c}{d}(", .{ kind, i });
            for (0..14) |j| if (i != j) try many.print(a, "P<{c}{d}>,", .{ kind, j });
            try many.appendSlice(a, if (kind == 'U' and i == 13) "N);" else "u8);");
        }
    }
    const small =
        " auto trait Au{} trait Cl{} struct N; impl !Au for N{} struct P<T>(*const T); fn need<T:Au>(){} struct Ka(P<Kb>); struct Kb(P<Ka>); struct Kd(P<Ka>,P<Ke>); struct Ke(P<Kd>,P<Ka>,N);";
    try sources(false, [_]struct { []const u8, u16 }{
        .{ try mem.concat(a, u8, &.{ "fn f() {need::<T0>()}", many.items }), 0 },
        .{ "fn f() {need::<Ka>()}" ++ small, 0 },
    });
    try sources(false, [_]struct { void, []const u8, u16 }{
        .{ {}, try mem.concat(a, u8, &.{ "fn f() {need::<U0>()}", many.items }), 277 },
        .{ {}, "fn f() {need::<Kd>()}" ++ small, 277 },
        // A goal between them that a cycle does not prove keeps its error, though `Kg: Au` held before it.
        .{
            {},
            "fn f() {need::<Kx>()}" ++
                small ++
                " struct Kg(P<Kx>); struct Kx; struct Kw; impl Au for Kx where Kg:Au, Kw:Cl {} impl Cl for Kw where Kg:Au {}",
            275,
        },
    });
}

test "rust.flow a trait can have any number of supertraits" {
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var head: ArrayList(u8) = .empty;
    var tail: ArrayList(u8) = .empty;
    for (0..1100) |i| {
        try head.print(a, "{s}S{d}", .{ if (i == 0) "" else "+", i });
        try tail.print(a, " trait S{d}{{}}", .{i});
    }
    try tail.appendSlice(a, " trait Last{fn last(&self);} fn need<T:Last>(x:&T){}");
    try sources(false, [_]struct { []const u8, u16 }{
        .{
            try mem.concat(
                a,
                u8,
                &.{ "fn f<T:All>(x:&T) {need(x);x.last()} trait All:", head.items, "+Last{}", tail.items },
            ),
            0,
        },
    });
    // One without end is refused, not followed.
    try sources(false, [_]struct { void, []const u8, u16 }{
        .{ {}, "fn f<T:G<u8>>(x:T) {need(x)} trait G<T>:G<V<T>>{} struct V<T>(T); trait Q{} fn need<T:Q>(x:T){}", 391 },
    });
}

// Every row was run through rustc.
test "rust.flow the signature of a closure proves its own bounds" {
    const n =
        " fn id<T>(x:&mut T)->&mut T{x} fn d<T,F:FnOnce(&mut T)->&mut T>(f:F){} fn two<T,F:FnOnce(&mut T)->(&mut T,u8)>(f:F){} fn need<'a,T:'a>(x:&'a u8){}";
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f<T>() {d::<T,_>(|x|id(x))}" ++ n, 0 },
        .{ "fn f<T>() {two::<T,_>(|x|(id(x),1))}" ++ n, 0 },
        .{ "fn f<T>() {|x:&u8|need::<'_,T>(x);}" ++ n, 0 },
        .{ "fn f<'a,T>(o:&'a u8) {|x:&'a T|need::<'a,T>(o);}" ++ n, 0 },
        .{ "fn f<'a,'b,T>(o:&'a u8,b:&'b T) {|x:&'b T|need::<'a,T>(o);}" ++ n, 1 },
        .{ "fn f<'a,T>(o:&'a u8) {|x:&'a T|{};}" ++ n, 0 },
        .{ "fn f<'a,'b>(o:&'a u8,p:&'b u8) {|x:&'a &'b u8|{};}" ++ n, 0 },
        .{ "fn f<'a,'b>(o:&'a u8,p:&'b u8) {|x:&'a &'b u8,y:&'b u8|->&'a u8{y};}" ++ n, 1 },
        .{ "fn f<'a>(o:&'a u8) {|x:W<&'a u8>|{};} struct W<T:'static>(T);" ++ n, 1 },
        .{ "fn f<'a,T>(o:&'a u8) {||need::<'a,T>(o);}" ++ n, 1 },
    });
}

// Every row was run through rustc.
test "rust.flow a parameter without a size moves where it stands" {
    const n =
        " struct V; impl D for V{fn release(&mut self){}} fn g(x:[V]){} fn n(x:[u8]){} fn t(x:str){} fn look<T:?S>(x:&T){} trait Tk{fn take(self);}";
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "impl Tk for [V]{fn take(self){look(&self);}}" ++ n, 0 },
        .{ "fn f(x:[V]) {look(&x); g(x)}" ++ n, 0 },
        .{ "fn f(x:[V]) {g(x); g(x)}" ++ n, 382 },
        .{ "fn f(x:[u8]) {n(x); n(x)}" ++ n, 382 },
        .{ "fn f(x:str) {t(x); look(&x)}" ++ n, 382 },
        .{ "fn f(x:&[V]) {g(*x)}" ++ n, 508 },
        .{ "fn f(x:&[u8]) {n(*x)}" ++ n, 508 },
        .{ "fn f(x:[V]) {let r=&x; g(x); look(r)}" ++ n, 505 },
    });
}

// Every row was run through rustc.
test "rust.flow a wrapper that coerces as its reference does shortens the object behind it" {
    const n =
        " #[lang=\"coerce_unsized\"] trait CoerceUnsized<T:?S>{} impl<'a,T:?S+Unsize<U>,U:?S> CoerceUnsized<&'a mut U> for &'a mut T{} trait Tr{} struct P<T>(T); struct Q<T>(*mut T); impl<X:CoerceUnsized<Y>,Y> CoerceUnsized<P<Y>> for P<X>{}";
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f<'s,'a:'s>(x:P<&'s mut (dyn Tr+'a)>)->P<&'s mut (dyn Tr+'s)> {x}" ++ n, 0 },
        .{ "fn f<'s,'a:'s>(x:P<&'s mut (dyn Tr+'s)>)->P<&'s mut (dyn Tr+'a)> {x}" ++ n, 1 },
        .{ "fn f<'s,'a:'s>(x:P<&'s mut (dyn Tr+'a)>)->P<&'a mut (dyn Tr+'a)> {x}" ++ n, 1 },
        .{ "fn f<'s,'a:'s>(x:Q<&'s mut (dyn Tr+'a)>)->Q<&'s mut (dyn Tr+'s)> {x}" ++ n, 1 },
    });
}

// Every row was run through rustc.
test "rust.flow a reborrow shortens the bound of an object as a move does" {
    const n = " trait Tr{} struct H<T:?S>(*mut T); fn go(x:&mut dyn Tr){}";
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f(a:&mut dyn Tr,b:&mut dyn Tr,c:bool) {go(if c{b}else{a}); go(a)}" ++ n, 0 },
        .{ "fn f(a:&mut dyn Tr,b:&mut dyn Tr,c:bool) {let r:&mut dyn Tr=if c{b}else{a}; go(a); go(r)}" ++ n, 499 },
        .{ "fn f<'s,'a:'s>(x:&'s mut (dyn Tr+'s))->&'s mut (dyn Tr+'a) {&mut *x}" ++ n, 1 },
        .{ "fn f<'s,'a:'s>(x:&'s mut &'s mut (dyn Tr+'a))->&'s mut &'s mut (dyn Tr+'s) {&mut *x}" ++ n, 1 },
        .{ "fn f<'s,'a:'s>(x:&'s mut H<dyn Tr+'a>)->&'s mut H<dyn Tr+'s> {&mut *x}" ++ n, 1 },
    });
}

// Every row was run through rustc. A refused one is a lifetime error there too, but the last two, which are gaps.
test "rust.flow the value of a const block has the lifetimes that its use needs" {
    const n =
        " enum O<T>{N,V(T)} struct M; trait R{} impl R for M{} impl M{const V:M=M;} struct I<'a>(fn(&'a u8)->&'a u8); const fn two<'a>()->(O<I<'a>>,O<I<'a>>){(O::N,O::N)} const fn st()->O<I<'static>>{O::N} fn or<T>(o:O<T>,x:T)->T{x}";
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f<'a>(x:&'a u8)->O<&'a M> {const{O::V(&M::V)}}" ++ n, 0 },
        .{ "fn f<'a>(x:&'a u8)->O<I<'a>> {const{O::N}}" ++ n, 0 },
        .{ "fn f<'a,T>(x:&'a T)->O<&'a T> {const{O::N}}" ++ n, 0 },
        .{ "fn f()->O<I<'static>> {const{st()}}" ++ n, 0 },
        .{ "fn f<'a>(x:&'a u8)->&'static u8 {or(const{O::<&u8>::N},x)}" ++ n, 1 },
        .{ "fn f<T>(x:&mut T)->&mut T {let g=const{ident::<T>}; g(x)} fn ident<T>(x:&mut T)->&mut T{x}" ++ n, 0 },
        .{
            "fn f<T>(x:&mut T)->&mut T {let g=const{if true{one::<T>}else{ident::<T>}}; g(x)} fn one<T>(x:&mut T)->&mut T{x} fn ident<T>(x:&mut T)->&mut T{x}" ++ n,
            0,
        },
        .{
            "fn f<T:'static>(x:&mut T)->&'static mut T {let g=const{if true{one::<T>}else{ident::<T>}}; g(x)} fn one<T>(x:&mut T)->&mut T{x} fn ident<T>(x:&mut T)->&mut T{x}" ++ n,
            1,
        },
    });
    try sources(false, [_]struct { enum { refused }, []const u8, u16 }{
        .{ .refused, "fn f<'a>(x:&'a u8)->O<I<'a>> {const{st()}}" ++ n, 1 },
        .{ .refused, "fn f<'a,'b>(x:&'a u8,y:&'b u8)->(O<I<'a>>,O<I<'b>>) {const{two()}}" ++ n, 1 },
        .{ .refused, "fn f<'a>(x:&'a u8)->O<I<'a>> {const{O::<I<'a>>::N}}" ++ n, 0 },
        .{ .refused, "fn f<'a>(x:&'a u8)->(O<I<'a>>,O<I<'a>>) {const{two()}}" ++ n, 0 },
    });
}

// Every row was run through rustc.
test "rust.flow a const block infers elided lifetimes in call type arguments" {
    const n = " const fn identity<T>(x:T)->T{x}";
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f(){const{identity::<&str>(\"x\")};}" ++ n, 0 },
        .{ "fn f(){let _: &'static str=const{identity::<&'_ str>(\"x\")};}" ++ n, 0 },
        .{ "fn f(){const{identity::<&'static str>(\"x\")};}" ++ n, 0 },
        .{
            "fn f(){let _:(&'static str,&'static str)=const{identity::<(&str,&str)>((\"x\",\"y\"))};}" ++ n,
            0,
        },
        .{
            "fn f<'a>(x:&'a u8)->&'static u8 {or(const{identity::<O<&u8>>(O::N)},x)} enum O<T>{N,V(T)} fn or<T>(o:O<T>,x:T)->T{x}" ++ n,
            1,
        },
    });
}

// Every row was run through rustc.
test "rust.flow a signature proves what the arguments of its projections need" {
    const n = " fn need<'a,T:'a>(){} trait Id{type O;} impl<T> Id for T{type O=u8;} trait As<A>{type O;}";
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f<'a,T>(x:<&'a T as Id>::O) {need::<'a,T>()}" ++ n, 0 },
        .{ "fn f<'a,T,R:As<&'a T>>(x:R::O) {need::<'a,T>()}" ++ n, 0 },
        .{ "fn f<'a,T,R:As<&'a T>>(x:R)->R::O {need::<'a,T>(); loop{}}" ++ n, 0 },
        .{ "fn f<'a,T,R:As<&'a T>>(x:R) {need::<'a,T>()}" ++ n, 1 },
        .{ "fn f<'a,'b,T,R:As<&'a T>>(x:R::O,y:&'b u8) {need::<'b,T>()}" ++ n, 1 },
    });
    // What the item itself asks for.
    const own =
        " struct Hsx<T,S>(T,S); trait Nox{} trait Itx{type O;} fn need<'n,X:'n>(){} trait Gtx{type I<'a> where Self:'a;} trait Sqx<T>{type I<'a> where Self:'a; fn k<'c>(&'c self)->Self::I<'c>; fn m<'b>(i:Self::I<'b>);} ";
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f<'b,T:Gtx>(i:T::I<'b>){need::<'b,T>()}" ++ own, 0 },
        .{ "fn f<'b,T:Gtx>(i:&'b u8){need::<'b,T>()}" ++ own, 1 },
        .{ "fn g<'b,T:Gtx>(i:&'b u8){f::<T>(i);} fn f<'b,T:Gtx>(i:&'b u8)->T::I<'b>{loop{}}" ++ own, 0 },
        .{ "fn g<'b,T:Gtx+'b>(i:&'b u8){f::<T>(i);} fn f<'b,T:Gtx>(i:&'b u8)->T::I<'b>{loop{}}" ++ own, 0 },
    });
    // The associated type's own clause is implied where the type is written.
    const v =
        " trait Vx{type S<'a>:'a where Self:'a; type B<'a>:'a where Self:'a; fn by<'a,'b:'a>(v:&'a Self::S<'b>)->Self::B<'a> where Self:'b;} fn nd<'a,T:'a>(x:&'a u8){}";
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn dx<K:Vx>(k:&K::S<'_>){K::by(k);}" ++ v, 0 },
        .{ "fn dx<'b,K:Vx>(k:&'b u8){nd::<'b,K>(k);}" ++ v, 1 },
        .{ "fn dx<'b,'c,K:Vx>(k:&'b K::S<'c>,u:&'c u8){nd::<'c,K>(u);}" ++ v, 0 },
        .{ "fn dx<'b,'c,K:Vx>(k:&'b K::S<'b>,u:&'c u8){nd::<'c,K>(u);}" ++ v, 1 },
    });
    const q = " trait Q<'a,'h>:S{type H; fn f(h:&'h mut Self::H)->Self;}";
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "impl<'a,'h> Q<'a,'h> for &'h u8{type H=&'a u8; fn f(h:&'h mut Self::H)->Self{*h}}" ++ q, 0 },
        .{ "impl<'a,'h> Q<'a,'h> for &'h u8{type H=(u8,&'a u8); fn f(h:&'h mut Self::H)->Self{h.1}}" ++ q, 0 },
        .{ "impl<'a,'h> Q<'a,'h> for &'a u8{type H=(u8,&'a u8); fn f(h:&'h mut Self::H)->Self{&h.0}}" ++ q, 1 },
        .{
            "impl<'a,'b,'h> Q<'b,'h> for (&'h u8,&'a u8){type H=(&'a u8,&'b u8); fn f(h:&'h mut Self::H)->Self{(h.1,h.1)}}" ++ q,
            1,
        },
    });
}

// Every row was run through rustc.
test "rust.flow a bound on a parameter hides the impls that its projection could come from" {
    const n =
        " enum Re<T,E>{O(T),N(E)} trait To<T>{type E; fn to(self)->Re<T,Self::E>;} impl<T,U:Of<T>> To<U> for T{type E=U::E; fn to(self)->Re<U,U::E>{loop{}}} trait Of<T>{type E;} struct Q<'a>(&'a u8);";
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f<'s,P:To<Q<'s>>>(p:P)->Re<Q<'s>,P::E> {p.to()}" ++ n, 0 },
        .{ "fn f<'s,'t,P:To<Q<'s>>>(p:P)->Re<Q<'t>,P::E> {p.to()}" ++ n, 1 },
    });
}

// Every row was run through rustc.
test "rust.flow a promise about a projection is one about the lifetimes that it names" {
    const m =
        " trait Cf{type F<'d>; fn eq<'a>(a:&Self::F<'a>,b:&Self::F<'a>)->bool;} struct Mo<C:Cf>{v:Op<C::F<'static>>} enum Op<T>{O(T),N} fn conv<T,U>(t:T)->U{loop{}} fn need<'a,T:'a>(t:&T,r:&'a u8){} fn val<C:Cf>(m:&Mo<C>)->Op<&C::F<'_>>{loop{}}";
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f<'d,C:Cf>(d:&'d C::F<'static>)->&'d C::F<'d>{conv::<&'d C::F<'static>,&'d C::F<'d>>(d)}" ++ m, 0 },
        .{
            "fn f<C:Cf>(m:&Mo<C>)->Op<&C::F<'_>>{match &m.v{Op::O(v)=>Op::O(conv::<&C::F<'static>,&C::F<'_>>(v)),Op::N=>Op::N}}" ++ m,
            0,
        },
        .{ "fn f<'d,C:Cf>(m:&'d Mo<C>,v:&C::F<'d>)->bool{match val(m){Op::O(o)=>C::eq(o,v),Op::N=>false}}" ++ m, 0 },
        .{ "fn f<'a,'b,C:Cf>(d:&'a C::F<'a>,e:&'b C::F<'b>,r:&'b u8){need::<'b,C::F<'b>>(e,r)}" ++ m, 0 },
        .{ "fn f<'a,'b,C:Cf>(d:&'a C::F<'a>,e:&'b C::F<'b>,r:&'b u8){need::<'b,C::F<'a>>(d,r)}" ++ m, 1 },
        .{ "fn f<'a,'b,C:Cf>(d:&'a C::F<'static>,e:&'b C::F<'b>,r:&'b u8){need::<'b,C::F<'static>>(d,r)}" ++ m, 1 },
        .{ "fn f<'a,'b,C:Cf>(d:&'a C::F<'a>,e:&'b C::F<'b>)->bool{C::eq(d,e)}" ++ m, 1 },
    });
}

// Every row was run through rustc.
test "rust.flow an object owes the lifetimes that its trait asks of what it lists" {
    const m =
        " trait Z<'a>{type I:'a;fn n(&'a mut self)->Self::I;} trait R<'a>:Z<'a>{fn r(&self){}} fn need<'a,T:Z<'a>+?S>(t:&T){} fn needr<'a,T:R<'a>+?S>(t:&T){}";
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f<'f>(s:&mut (dyn for<'a> Z<'a,I=(&'a u8,u64)>+'f))->u64{let (k,v)=s.n(); v}" ++ m, 0 },
        .{ "fn f<'a,'b:'a>(s:&(dyn Z<'a,I=&'b u8>+'a)){need::<'a,_>(s)}" ++ m, 0 },
        .{ "fn f<'a,'b>(s:&dyn Z<'a,I=&'b u8>){need::<'a,_>(s)}" ++ m, 1 },
        .{ "fn f<'a,'b:'a>(s:&(dyn R<'a,I=&'b u8>+'a)){needr::<'a,_>(s)}" ++ m, 0 },
        .{ "fn f<'a,'b>(s:&dyn R<'a,I=&'b u8>){needr::<'a,_>(s)}" ++ m, 1 },
    });
}

// Every row was run through rustc.
test "rust.flow a bound that names a projection is a bound by its value" {
    const m = " trait M<A>{fn m(&self,a:A){}} trait G{type V;} fn need<T:for<'a> M<&'a T>>(t:&T){}";
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f<T:G<V=T>+for<'a> M<&'a <T as G>::V>>(t:&T){need(t)}" ++ m, 0 },
        .{ "fn f<T:G<V=T>+for<'a> M<&'a <T as G>::V>>(t:&T){t.m(t)}" ++ m, 0 },
        .{ "fn f<T:'static+G<V=T>+M<&'static <T as G>::V>>(t:&'static T){t.m(t)}" ++ m, 0 },
        .{ "fn f<'b,T:'static+G<V=T>+M<&'static <T as G>::V>>(t:&'b T){t.m(t)}" ++ m, 1 },
        // Two such bounds that differ in words give one value.
        .{
            "fn f<E:Ud>(t:&E::X)->&'static u8{val::<E::X,E::B>(t)} trait Ua<A>{type O;} trait Ub:Ua<Self::N,O=&'static u8>{type N;} trait Uc:Ub<N=Self::A>+Ua<Self::A,O=&'static u8>{type A;} trait Ud{type X:Uc<A=Self::B>;type B;} fn val<T:Ua<A>,A>(t:&T)->T::O{loop{}}",
            0,
        },
    });
}

// Every row was run through rustc.
test "rust.flow a temporary lives as long as the bindings that the source extends it to" {
    const own = " struct Own(i32); impl D for Own{fn release(&mut self){}} fn g()->Own{Own(1)}";
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f()->i32 {let x=R{a:&g()}; x.a.0} struct R<'a>{a:&'a Own}" ++ own, 0 },
        .{ "fn f()->i32 {let x=(&g(),[&g()]); x.0.0+x.1[0].0}" ++ own, 0 },
        .{ "fn f()->i32 {let x=T(&g()); x.0.0} struct T<'a>(&'a Own);" ++ own, 0 },
        .{ "fn f(c:bool)->i32 {let x=if c {&g()} else {match c {true=>&g(),_=>{let y=1; &g()}}}; x.0}" ++ own, 0 },
        .{ "fn f()->i32 {let (ref a,_)=(g(),1); a.0}" ++ own, 0 },
        .{
            "fn f(c:bool)->i32 {let O::S(x)=(if c {O::S(&g())} else {O::N}) else {return 0}; x.0} enum O<T>{S(T),N}" ++
                own,
            0,
        },
        .{ "fn f()->i32 {let x=h(&g()); x.0} fn h(x:&Own)->&Own{x}" ++ own, 716 },
        .{ "fn f()->i32 {let x; x=&g(); x.0}" ++ own, 716 },
        .{ "fn f(c:bool)->&'static Own {let x=if c {&g()} else {&g()}; x}" ++ own, 515 },
    });
}

test "rust.flow what a matched value lends from lives as long as the statement around the match" {
    const own =
        " struct Own(i32); impl D for Own{fn release(&mut self){}} fn g()->Own{Own(1)} enum O<T>{S(T),N} impl Own{fn lend(&self)->O<&i32>{O::S(&self.0)}}";
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f()->i32{h(match g().lend(){O::S(x)=>x,O::N=>&2})} fn h(x:&i32)->i32{*x}" ++ own, 0 },
        .{ "fn f()->i32{let x=*match g().lend(){O::S(x)=>x,O::N=>return 0}; x}" ++ own, 0 },
        .{ "fn f()->i32{let x=match g().lend(){O::S(x)=>x,O::N=>&2}; *x}" ++ own, 716 },
    });
}

test "rust.flow a value ends before the temporaries that its making left" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{
            "fn f(x:&mut i32){w(&mut g(x));} struct G<'a>(&'a mut i32); impl<'a> D for G<'a>{fn release(&mut self){}} struct W<'a>(&'a mut i32); impl<'a> D for W<'a>{fn release(&mut self){}} fn g(x:&mut i32)->G<'_>{G(x)} fn w<'b>(x:&'b mut G<'_>)->W<'b>{W(x.0)}",
            0,
        },
        .{
            "fn f(x:&mut i32)->i32{e(w(&mut g(x)))} struct G<'a>(&'a mut i32); impl<'a> D for G<'a>{fn release(&mut self){}} struct W<'a>(&'a mut i32); impl<'a> D for W<'a>{fn release(&mut self){}} fn g(x:&mut i32)->G<'_>{G(x)} fn w<'b>(x:&'b mut G<'_>)->W<'b>{W(x.0)} fn e(x:W<'_>)->i32{1}",
            0,
        },
        .{
            "fn f(){let x=&W(&1,&g()); x.0;} struct W<'a>(&'a i32,&'a G); impl<'a> D for W<'a>{fn release(&mut self){}} struct G(i32); impl D for G{fn release(&mut self){}} fn g()->G{G(1)}",
            0,
        },
        .{
            "fn f(){let ref x=W(&g()); x.0;} struct W<'a>(&'a G); impl<'a> D for W<'a>{fn release(&mut self){}} struct G(i32); impl D for G{fn release(&mut self){}} fn g()->G{G(1)}",
            0,
        },
        .{
            "fn f(){let x=w(&g()); x.0;} struct W<'a>(&'a G); impl<'a> D for W<'a>{fn release(&mut self){}} struct G(i32); impl D for G{fn release(&mut self){}} fn g()->G{G(1)} fn w(x:&G)->W<'_>{W(x)}",
            716,
        },
    });
}

test "rust.flow a bound of a supertrait holds under a binder and through an associated type" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f<T:for<'a> Y<'a>>(x:T){K(x);} trait Y<'a>:'static{type O;} struct K<T:'static>(T);", 0 },
        .{ "fn f<T:for<'a> Y<'a>>(x:T){K(x);} trait Y<'a>:'a{type O;} struct K<T:'static>(T);", 0 },
        .{ "fn f<'b,T:Y<'b>>(x:T){K(x);} trait Y<'a>:'a{type O;} struct K<T:'static>(T);", 1 },
        .{ "fn f<T:for<'a> Y<'a>>(x:T){K(x);} trait Y<'a>{type O;} struct K<T:'static>(T);", 1 },
        .{ "fn g<T:Z>(x:T::O){K(x);} trait U:'static{} trait Z{type O:U;} struct K<T:'static>(T);", 0 },
        .{ "fn g<T:Z>(x:T::O){K(x);} trait U{} trait Z{type O:U;} struct K<T:'static>(T);", 1 },
        .{ "fn f<'a>(x:*mut &'static i32)->*mut &'a i32{x as *mut &'a i32} ", 0 },
        .{ "fn f<'a>(x:*mut &'static i32)->*mut &'a i32{x} ", 1 },
    });
}

test "rust.flow a projection that a bound keeps from its impl still has the lifetimes of its value" {
    const items =
        "trait J{type O; fn b(&mut self)->Self::O;} trait K:J{fn e(&mut self)->Self::O;} struct I<'a>(&'a i32); impl<'a> J for I<'a>{type O=&'a i32; fn b(&mut self)->&'a i32{self.0}} fn same<X:J>(x:X,y:X::O){}";
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f<'a>(mut i:I<'a>)-><I<'a> as J>::O where I<'a>:K{i.e()} " ++ items, 0 },
        .{ "fn f<'a>(mut i:I<'a>,k:I<'a>) where I<'a>:K{let y=i.e(); same(k,y)} " ++ items, 0 },
    });
    try sources(false, [_]struct { enum { refused }, []const u8, u16 }{
        .{ .refused, "fn f<'a,'b>(mut i:I<'a>)-><I<'b> as J>::O where I<'a>:K,I<'b>:K{i.e()} " ++ items, 1 },
        .{
            .refused,
            "fn f<'a,'b>(mut i:I<'a>,k:I<'b>) where I<'a>:K,I<'b>:K{let y=i.e(); same::<I<'b>>(k,y)} " ++ items,
            1,
        },
    });
}

test "rust.flow a projection whose impl takes its value from the projection stands for itself" {
    const items =
        " trait Call<A>{type O; fn call(&self,a:A)->Self::O;} trait Unary<A>:Call<A,O=<Self as Unary<A>>::R>{type R;} impl<F,A,R> Unary<A> for F where F:Call<A,O=R>{type R=R;}";
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f<'a,F:Unary<&'a i32>>(g:F,x:&'a i32)->F::R{let y=g.call(x); y}" ++ items, 0 },
    });
    try sources(false, [_]struct { enum { refused }, []const u8, u16 }{
        .{
            .refused,
            "fn f<'a,'b,F:Unary<&'a i32>+Unary<&'b i32>>(g:F,x:&'b i32)-><F as Unary<&'a i32>>::R{let y=<F as Call<&'b i32>>::call(&g,x); y}" ++ items,
            1,
        },
    });
}

test "rust.flow a reference lent again to an argument is not in use until the call" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f(x:&mut (i32,i32))->i32{g(x,x.0)} fn g(x:&mut (i32,i32),y:i32)->i32{y}", 0 },
        .{
            "fn f(x:&mut (i32,i32))->i32{g(x,h(x))} fn h(x:&(i32,i32))->i32{1} fn g(x:&mut (i32,i32),y:i32)->i32{y}",
            0,
        },
        .{
            "fn f(x:&mut (i32,i32))->i32{g(x,h(x),1)} fn h(x:&(i32,i32))->&(i32,i32){x} fn g(x:&mut (i32,i32),y:&(i32,i32),z:i32)->i32{z}",
            502,
        },
        .{ "fn f(mut x:(i32,i32))->i32{g(&mut x,x.0)} fn g(x:&mut (i32,i32),y:i32)->i32{y}", 503 },
        .{ "fn f(x:&mut (i32,i32)){g(x,x)} fn g(x:&mut (i32,i32),y:&mut (i32,i32)){}", 499 },
        .{ "fn f(x:&mut (i32,i32))->i32{g(x,{x.0=1;2})} fn g(x:&mut (i32,i32),y:i32)->i32{y}", 506 },
        .{ "fn f(x:&mut [i32;2])->i32{g(x,x[0])} fn g(x:&mut [i32],y:i32)->i32{y}", 503 },
    });
}

test "rust.flow what an index or a guard has tested stays as it is" {
    const items = " enum O{N,Y(i32)} struct R(i32); enum P<T>{V(T),W}";
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f(mut x:&[&[i32]],y:&[&[i32]])->i32{x[1][{x=y;2}]}" ++ items, 510 },
        .{ "fn f<'a>(mut x:&'a [&'a [i32]],y:&'a [&'a [i32]])->i32{x[{x=y;0}][2]}" ++ items, 0 },
        .{ "fn f<'a>(mut x:&'a [&'a [i32];1],y:&'a [&'a [i32];1])->i32{x[0][{x=y;2}]}" ++ items, 0 },
        .{ "fn f(mut x:&[&[i32;3]],y:&[&[i32;3]])->i32{x[1][{x=y;2}]}" ++ items, 510 },
        .{ "fn f(mut x:&[&[[i32;1]]],y:&[&[[i32;1]]])->i32{x[1][{x=y;2}][0]}" ++ items, 510 },
        .{ "fn f(mut x:&[&[[i32;4]]],y:&[&[[i32;4]]])->i32{x[1][1][{x=y;2}]}" ++ items, 510 },
        .{
            "fn f<'a>(mut x:&'a mut [&'a mut [i32]],y:&'a mut [&'a mut [i32]]){x[0][{x[0][0]=1;x=y;0}];}" ++ items,
            510,
        },
        .{ "fn f(x:&mut [&mut [usize]])->usize{x[0][{x[0][0]=1;0}]}" ++ items, 0 },
        .{ "fn f(x:&mut [[usize;3]])->usize{x[0][{let y=&mut *x;y[0][1]}]}" ++ items, 0 },
        .{ "fn f(mut x:O)->i32{match x{O::Y(_) if {x=O::N;false}=>1,_=>0}}" ++ items, 510 },
        .{ "fn f(mut x:O)->i32{match x{O::Y(_) if {let y=&mut x;*y=O::N;false}=>1,_=>0}}" ++ items, 510 },
        .{ "fn f(mut x:O)->i32{match x{O::Y(a) if a>1=>1,_=>{x=O::N;0}}}" ++ items, 0 },
        .{ "fn f(mut x:(O,i32))->i32{match x.0{O::Y(_) if {x.1=2;false}=>1,_=>x.1}}" ++ items, 0 },
        .{ "fn f(mut x:(i32,O))->i32{match x{(1,_) if {x.1=O::N;false}=>1,_=>0}}" ++ items, 0 },
        .{ "fn f(mut x:(i32,O))->i32{match x{(1,_) if {x.0=3;false}=>1,_=>0}}" ++ items, 510 },
        .{ "fn f(mut x:(i32,O))->i32{match x{(1,_) if {x=(2,O::N);false}=>1,_=>0}}" ++ items, 510 },
        .{ "fn f(mut x:i32)->i32{match x{_ if {x=2;false}=>1,_=>0}}" ++ items, 0 },
        .{ "fn f(mut x:i32)->i32{match x{_ if {x=2;false}=>1,3=>2,_=>0}}" ++ items, 510 },
        .{ "fn f(mut x:i32)->i32{match x{1..=4 if {x+=1;true}=>1,_=>0}}" ++ items, 510 },
        .{
            "fn f<'a>(mut x:&'a mut (O,i32),y:&'a mut (O,i32))->i32{match x.0{O::Y(_) if {x.1=1;x=y;false}=>1,_=>0}}" ++
                items,
            510,
        },
        .{ "fn f<'a>(mut x:&'a mut (O,i32))->i32{match x.0{O::Y(_) if {x.1=1;false}=>1,_=>x.1}}" ++ items, 0 },
        .{ "fn f<'a>(mut x:&'a mut [i32],y:&'a mut [i32])->i32{match *x{[a,_] if {x=y;false}=>1,_=>0}}" ++ items, 510 },
        .{ "fn f<'a>(mut x:&'a mut [i32])->i32{match *x{[_,_] if {x[0]=4;false}=>1,_=>0}}" ++ items, 0 },
        .{ "fn f(x:O,mut n:i32)->i32{match x{O::Y(a) if {n+=a;n>3}=>n,O::N if {let a=1;a==n}=>n,_=>0}}" ++ items, 0 },
        .{ "fn f(mut x:(O,O))->i32{match x{(O::Y(1),_)|(_,O::Y(_)) if {x.1=O::N;false}=>1,_=>0}}" ++ items, 510 },
        .{ "fn f(x:O)->i32{match x{O::Y(_) if {let y=x;true}=>1,_=>0}}" ++ items, 0 },
        .{ "fn f(mut x:(R,O))->i32{let r=x.0;match x.1{O::Y(_) if {x.0=R(2);false}=>1,_=>r.0}}" ++ items, 0 },
        .{
            "fn f(mut x:(i32,O))->i32{const C:(i32,bool)=(1,true); let mut y=(1,true); match y{C if {y.1=false;false}=>1,_=>0}}" ++ items,
            510,
        },
        .{
            "fn f(mut x:O)->i32{loop{match x{O::Y(a) if a>1=>return a,O::Y(ref mut a) if *a>7=>*a=3,O::Y(a)=>x=O::Y(a+1),O::N=>return 0}}}" ++ items,
            0,
        },
        .{ "fn f(mut x:P<(i32,O)>)->i32{match x{P::V((_,O::N)) if {x=P::W;false}=>1,_=>0}}" ++ items, 510 },
        .{ "fn f(mut x:P<(i32,O)>)->i32{match x{P::V((ref mut n,O::N)) if {*n==1}=>{*n=2;1},_=>0}}" ++ items, 0 },
    });
}

test "rust.flow a block that leaves by a statement has no value to give a lifetime to" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f(b:&u8)->&u8{return b;}", 0 },
        .{ "fn f(s:&u8)->u8{let i=if *s==1{s}else{return 0;}; *i}", 0 },
        .{ "fn f(s:u8)->O<&'static u8>{O::A(match s{1=>&1,_=>{return O::B;}})} enum O<T>{A(T),B}", 0 },
        .{ "fn f<'a,'b>(s:&'a u8,t:&'b u8)->&'b u8{let i=if *s==1{s}else{return t;}; i}", 1 },
    });
}

test "rust.flow a lifetime that a closure names is the one around it" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f<'a,F:X<'a>>(s:&'a u8,f:F){let g=|k:&'a u8|f.x(k); g(s)} trait X<'a>{fn x(&self,x:&'a u8);}", 0 },
        .{
            "fn f<'a,F:X<'a>>(s:&'a u8,f:F){let g=|k:&'a u8,j:&u8|{f.x(k);*j}; g(s,&1); {let q=2; g(s,&q);}} trait X<'a>{fn x(&self,x:&'a u8);}",
            0,
        },
        .{ "fn f(s:&'static u8)->&'static u8{let g=|k:&'static u8|k; g(s)}", 0 },
        .{
            "fn f<'a,F:X<'a>>(s:&'a u8,f:F){let g=|k:&'a u8,j:&u8|{f.x(k);*j}; {let q=2; g(&q,s);}} trait X<'a>{fn x(&self,x:&'a u8);}",
            597,
        },
        .{ "fn f<'a,'b>(s:&'b u8)->&'a u8{let g=|k:&'a u8|k; g(s)}", 1 },
    });
}

test "rust.flow an opaque result captures the lifetimes that its edition and its owner say" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f<'a>(s:&'a u8)->impl M+'a{s} trait M{} impl<'a> M for &'a u8{}", 0 },
        .{ "fn f(s:&u8)->impl N<V=&u8>{s} trait N{type V;} impl<'a> N for &'a u8{type V=&'a u8;}", 0 },
    });
}

test "rust.flow an object that names no lifetime has the one that any trait above asks for" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f<'b>(a:&'b &'b mut dyn G)->&'b &'b mut (dyn G+'static){a} trait P:'static{} trait G:P{}", 0 },
        .{
            "fn f<'b>(a:&'b &'b mut dyn G)->&'b &'b mut (dyn G+'static){a} trait P<'x>:'static{} trait G:for<'x> P<'x>{}",
            0,
        },
        .{
            "fn f<'a,'b>(a:&'b &'b mut dyn G<'a>)->&'b &'b mut (dyn G<'a>+'a){a} trait P<'a>:'a{} trait G<'a>:P<'a>{}",
            0,
        },
        .{
            "fn f<'a,'b>(a:&'b &'b mut dyn G<'a>)->&'b &'b mut (dyn G<'a>+'static){a} trait P<'a>:'a{} trait G<'a>:P<'a>{}",
            1,
        },
        .{ "fn f<'b>(a:&'b &'b mut dyn G)->&'b &'b mut (dyn G+'static){a} trait P{} trait G:P{}", 1 },
    });
}

test "rust.flow a binding has exactly its part of the type that is written on its pattern" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{
            "fn f<'a>(x:&'a u8,s:&'static u8)->&'static u8 {let ((y,_z),):(P<'a>,)=((s,x),); y} type P<'a>=(&'a u8,&'a u8);",
            1,
        },
        .{
            "fn f<'a>(x:&'a u8,s:&'static u8)->&'static u8 {let ((y,_z),):(P<'static,'a>,)=((s,x),); y} type P<'a,'b>=(&'a u8,&'b u8);",
            0,
        },
        .{
            "fn f<'a>(x:&'a u8,s:&'static u8)->&'static u8 {let ((y,_z),):(P,)=((s,x),); y} type P<'a,'b>=(&'a u8,&'b u8);",
            0,
        },
        .{ "fn f<'a>(x:&'a u8)->&'static u8 {let (ref y,_z):(&'a u8,u8)=(&2,4); *y}", 1 },
        .{ "fn f<'a>(x:&'a u8)->&'static u8 {let (ref y,_z):(&'static u8,u8)=(&2,4); *y}", 0 },
        .{
            "fn f<'a>(x:&'a u8,s:&'static u8)->&'static u8 {let Z{y,..}:Z<'a>=Z{y:s,n:1}; y} struct Z<'a>{y:&'a u8,n:u8}",
            1,
        },
        .{
            "fn f<'a>(x:&'a u8,s:&'static u8)->&'static u8 {let Z{y,..}:Z<'static>=Z{y:s,n:1}; y} struct Z<'a>{y:&'a u8,n:u8}",
            0,
        },
        .{ "fn f<'a>(x:&'a u8,s:&'static u8)->&'static u8 {let [y,_]:[&'a u8;2]=[s,s]; y}", 1 },
        .{ "fn f<'a>(x:&'a u8,s:&'static u8)->&'static u8 {let (y,_z):&(&'a u8,u8)=&(s,1); *y}", 1 },
        .{ "fn f<'a>(x:&'a u8,s:&'static u8)->&'static u8 {let &(y,_z):&(&'a u8,u8)=&(s,1); y}", 1 },
        .{
            "fn f<'a>(x:&'a u8,s:&'static u8)->&'static u8 {let O::A(y):O<&'a u8>=O::A(s) else {return s}; y} enum O<T>{A(T),B}",
            1,
        },
        .{
            "fn f<'a>(x:&'a u8,s:&'static u8)->&'static u8 {let O::A(y):O<&'static u8>=O::A(s) else {return s}; y} enum O<T>{A(T),B}",
            0,
        },
        .{ "fn f<'a>(x:&'a u8,s:&'static u8)->&'static u8 {let (y,z):(&'a u8,u8); y=s; z=1; y}", 1 },
        .{ "fn f<'a>(x:&'a u8,s:&'static u8)->&'static u8 {let (y,_z)=(s,x); y}", 0 },
        .{ "fn f<'a>(x:&'a u8,s:&'static u8)->&'static u8 {let (y,_):(&'a u8,_)=(s,x); y}", 1 },
        .{ "fn f<'a>(x:&'a u8,s:&'static u8)->&'static u8 {let (y,_):(_,&'a u8)=(s,x); y}", 0 },
        .{ "fn f<'a>(x:&'a u8,s:&'static u8)->&'static u8 {let y@(_,_z):(&'a u8,u8)=(s,1); y.0}", 1 },
        .{
            "fn f<'a>(x:&'static u8) {match x {<() as F<'a>>::C=>{}, &_=>{}}} trait F<'a>{const C:&'a u8;} impl<'a,T> F<'a> for T{const C:&'a u8=&22;}",
            1,
        },
        .{
            "fn f<'a>(x:&'a u8) {match x {<() as F<'static>>::C=>{}, &_=>{}}} trait F<'a>{const C:&'a u8;} impl<'a,T> F<'a> for T{const C:&'a u8=&22;}",
            0,
        },
        .{
            "fn f<'a>(x:&'static u8) {match x {<() as F>::C=>{}, &_=>{}}} trait F<'a>{const C:&'a u8;} impl<'a,T> F<'a> for T{const C:&'a u8=&22;}",
            0,
        },
        .{ "fn f<'a>(o:O<&'static u8>)->&'static u8 {match o {O::<&'a u8>::A(x)=>x, _=>&1}} enum O<T>{A(T),B}", 1 },
        .{
            "fn f<'a>(o:O<&'static u8>)->&'static u8 {match o {O::<&'static u8>::A(x)=>x, _=>&1}} enum O<T>{A(T),B}",
            0,
        },
        .{
            "fn f<'a>(o:O<&'static u8>)->&'static u8 {match o {O::<&'a u8>::A(ref x)=>*x, _=>&1}} enum O<T>{A(T),B}",
            1,
        },
        .{ "fn f<'a>(t:(&'static u8,u8))->&'static u8 {let g=|(y,_z):(&'a u8,u8)|->&'static u8 {y}; g(t)}", 1 },
        .{ "fn f<'a>(o:&O<&'static u8>)->&'static u8 {match o {O::<&'a u8>::A(x)=>x, _=>&1}} enum O<T>{A(T),B}", 1 },
        .{
            "fn f<'a>(o:&O<&'static u8>)->&'static u8 {match o {O::<&'static u8>::A(x)=>x, _=>&1}} enum O<T>{A(T),B}",
            0,
        },
        .{
            "fn f<'a>(o:O<&'static u8>)->&'static u8 {match o {O::<&'a u8>::A(x) if *x==2=>x, _=>&1}} enum O<T>{A(T),B}",
            1,
        },
        .{
            "fn f<'a>(o:O<&'static u8>)->&'static u8 {match o {O::<&'static u8>::A(x) if *x==2=>x, _=>&1}} enum O<T>{A(T),B}",
            0,
        },
    });
}

test "rust.flow a type written on a pattern, a closure's result or the first part of a path keeps its lifetimes" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f<'a>(x:&(&'a u8,u8))->&'a u8{let (a,_):(&'a u8,u8)=*x; a}", 0 },
        .{ "fn f<'a,'b>(x:(&'a u8,u8))->u8{let (_,b):(&'b u8,u8)=x; b}", 1 },
        .{ "fn f<'a>(x:(&'a u8,u8))->u8{let (_,b):(&'static u8,u8)=x; b}", 1 },
        .{ "fn f<'a>(x:&'a u8){let _:&'static u8=x;}", 1 },
        .{ "fn f<'a>(x:&'a u8){let _:&'a u8=id(x); let _:*const &'a u8=&raw const x;} fn id<T>(t:T)->T{t}", 0 },
        .{ "fn f<'a>(x:&'a u8){let _:&'static u8=id(x);} fn id<T>(t:T)->T{t}", 1 },
        .{ "fn f<'a>(x:&'a u8){let _:*const &'static u8=&raw const x;}", 1 },
        .{ "fn f<'a>(x:M<'a>)->&'a u8{let M::A(y):M<'a>=x else{loop{}}; y} enum M<'a>{A(&'a u8),B}", 0 },
        .{
            "fn f<'a>(x:M<'a>)->u8{let M::A(y):M<'static>=id(x) else{loop{}}; *y} enum M<'a>{A(&'a u8),B} fn id<T>(t:T)->T{t}",
            1,
        },
        .{ "fn f<'a>(s:Lent<'a>)->&'a u8{let Lent::<'a>{x}=s; x} struct Lent<'a>{x:&'a u8}", 0 },
        .{ "fn f<'a>(s:Lent<'static>)->&'a u8{let Lent::<'a>{x}=s; x} struct Lent<'a>{x:&'a u8}", 0 },
        .{ "fn f<'a>(s:Lent<'a>)->u8{let Lent::<'static>{x}=s; *x} struct Lent<'a>{x:&'a u8}", 1 },
        .{ "fn f<'a>(s:(Lent<'a>,u8))->u8{let (Lent::<'static>{x},_)=s; *x} struct Lent<'a>{x:&'a u8}", 1 },
        .{ "fn f<'a>(s:Lent<'a>)->u8{let B{x}=s; *x} struct Lent<'a>{x:&'a u8} type B=Lent<'static>;", 1 },
        .{ "impl<'a> Lent<'a>{fn f<'b>(s:Lent<'b>)->u8{let Self{x}=s; *x}} struct Lent<'a>{x:&'a u8}", 1 },
        .{ "impl<'a> Lent<'a>{fn f<'b:'a>(s:Lent<'b>)->u8{let Self{x}=s; *x}} struct Lent<'a>{x:&'a u8}", 0 },
        .{ "fn f<'a>(s:O<&'a u8>)->u8{match s{O::S::<&'static u8>(x)=>*x,_=>0}} enum O<T>{N,S(T)}", 1 },
        .{ "fn f<'a>(s:O<&'a u8>)->u8{match s{O::<&'static u8>::N=>1,_=>0}} enum O<T>{N,S(T)}", 1 },
        .{ "fn f<'a>(s:O<&'a u8>)->u8{match s{O::<&'static u8>::N|O::S(_)=>1}} enum O<T>{N,S(T)}", 1 },
        .{ "fn f<'a>(s:O<&'a u8>)->u8{match &s{O::<&'static u8>::S(x)=>**x,_=>0}} enum O<T>{N,S(T)}", 1 },
        .{ "fn f<'a>(s:O<&'a u8>)->u8{match &s{O::<&'a u8>::S(x)=>**x,_=>0}} enum O<T>{N,S(T)}", 0 },
        .{ "fn f<'a>(s:O<&'a u8>)->bool{if let O::<&'static u8>::S(_)=s{true}else{false}} enum O<T>{N,S(T)}", 1 },
        .{
            "fn f<X:V>(k:<X::M as V>::M)->u8{let g=<<X as V>::M as V>::M::m; g(k)} trait V{type M:V;fn m(self)->u8;}",
            0,
        },
        .{
            "fn f<'a>(x:&'a u8)->&'a u8{let g=<&'a u8 as V>::M::m; g(x)} trait V{type M:W;} trait W{fn m(self)->Self;} impl<'a> V for &'a u8{type M=&'a u8;} impl<'a> W for &'a u8{fn m(self)->Self{self}}",
            0,
        },
        .{
            "fn f<'a>(x:&'a u8)->&'a u8{let g=<&'static u8 as V>::M::m; g(x)} trait V{type M:W;} trait W{fn m(self)->Self;} impl<'a> V for &'a u8{type M=&'a u8;} impl<'a> W for &'a u8{fn m(self)->Self{self}}",
            1,
        },
        .{ "fn f<'a>(s:&'a u8)->&'a u8{let g=|k:&'a u8,j:&u8|->&'a u8{k}; g(s,s)}", 0 },
        // An object behind a reference lives as long as that reference, for any lifetime of it.
        .{ "fn f(){let c=|v:&dyn V|{}; is(c)} trait V{} fn is<T:FnMut(&dyn V)>(t:T){}", 0 },
        .{
            "fn f(){let c=|v:&dyn V<'_>|{}; is(c)} trait V<'a>{} fn is<T:for<'a,'b> FnMut(&'a (dyn V<'b>+'a))>(t:T){}",
            0,
        },
        .{ "fn f()->&'static u8{let g=|k:u8|->&'static u8{&1}; g(1)}", 0 },
        .{ "fn f(s:&u8){let g=|k:u8|->&'static u8{s}; g(1);}", 1 },
    });
}

test "rust.flow the body around a closure checks the lifetimes that its signature names" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f<'a>(s:&'a u8)->&'a u8{let g=|k:&'a u8,j:&u8|->&'a u8{k}; g(s,&1)}", 0 },
        .{ "fn f<'a,'b:'a>(){let c=|x:&'b i32|->&'a i32{x};}", 0 },
        .{ "fn f<'a,'b>(){let c=|x:&'a i32|->&'b i32{x};}", 1 },
        .{ "fn f<'a,'b>(s:&'a u8){let g=|k:u8|->&'b u8{s};}", 1 },
        .{ "fn f<'a,'b>(s:&'a u8){let g=|k:&'b u8|k; g(s);}", 1 },
        // The result has to be able to meet its outlives bounds, called or not; a bound by a trait is for the caller.
        .{ "fn f<'a>(s:&'a u8){let g=||->P<&'a u8>{loop{}};} struct P<T:'static>(T);", 1 },
        .{ "fn f<'a>(s:&'a u8){let g=||->fn(P<&'a u8>){loop{}};} struct P<T:'static>(T);", 1 },
        .{ "fn f<'a>(s:&'a u8){let g=||->P<&'static u8>{loop{}};} struct P<T:'static>(T);", 0 },
        .{ "fn f<'a,'b>(s:&'a u8,z:&'b u8){let g=||->&'a &'b u8{loop{}};}", 0 },
        .{ "fn f<'a>(s:&'a u8){let g=||->P<&'a u8>{loop{}};} struct P<T:B>(T); trait B{} impl B for &'static u8{}", 0 },
        .{ "fn f<'a>(s:&'a u8){let g=|x:P<&'a u8>|{};} struct P<T:B>(T); trait B{} impl B for &'static u8{}", 0 },
        .{ "fn f<'a>(s:&'a u8){let g=|x:P<&'a u8>|{};} struct P<T:'static>(T);", 1 },
        .{ "fn f<T>(){let g=||->P<T>{loop{}};} struct P<T:'static>(T);", 0 },
        .{ "fn f<T>(){let g=||->P<T>{loop{}}; g();} struct P<T:'static>(T);", 1 },
        .{ "fn f<T:'static>(){let g=||->P<T>{loop{}}; g();} struct P<T:'static>(T);", 0 },
    });
}

test "rust.flow a closure reborrows through a mutable input with both named and call lifetimes" {
    const holder =
        " struct Machine<'h>(&'h u8); trait Host<'h>{fn machine(&mut self)->&mut Machine<'h>;} struct Conv<'a,H>(&'a mut H);";
    const lend = "fn f<'a,'h,H:Host<'h>>(x:&mut Conv<'a,H>){within(x,|c|c.0.machine())}" ++ holder;
    const walk = " struct W<'a,'v,T>(&'a mut &'v u8,&'a mut T); impl<'a,'v,T> W<'a,'v,T>{fn go(&mut self){}}";
    try sources(false, [_]struct { []const u8, u16 }{
        .{ lend ++ " fn within<'h,S>(_:&mut S,_:impl Fn(&mut S)->&mut Machine<'h>){}", 0 },
        .{ lend ++ " fn within<S>(_:&mut S,_:impl Fn(&mut S)->&mut Machine<'static>){}", 1 },
        .{ "fn f<'v,T>(){let g=|w:&mut W<'_,'v,T>|w.go();}" ++ walk, 0 },
        .{ "fn f<'v,T>(){let g=|w:&mut W<'_,'v,T>|go(w);} fn go<T>(_:&mut W<'_,'static,T>){}" ++ walk, 1 },
    });
}

test "rust.flow a closure knows what the types of its captures say of a projection" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{
            "fn f<'s,'p,E:Ep<'s>>(i:&mut Ir<'s,'p,E>){let g=||{go(i);}; g2(g)} trait Ep<'a>{type E:'a;} struct Ir<'s,'p,E:Ep<'s>>(&'p mut E::E,&'s u8); fn go<'s,'p,E:Ep<'s>>(i:&mut Ir<'s,'p,E>){} fn g2<F:FnOnce()>(f:F){}",
            0,
        },
        .{
            "fn f<'s,'p,E:Ep<'s>>(i:&'p u8,e:&'p E::E,s:&'s u8){let g=||{let x=e; need::<'p,E::E>(i);};} trait Ep<'a>{type E;} fn need<'p,T:'p>(i:&'p u8){}",
            0,
        },
        // Not captured: the language does not look at what the body around knows.
        .{
            "fn f<'s,'p,E:Ep<'s>>(i:&'p u8,e:&'p E::E,s:&'s u8){let g=||{need::<'p,E::E>(i);};} trait Ep<'a>{type E;} fn need<'p,T:'p>(i:&'p u8){}",
            1,
        },
        .{
            "fn f<'s,'p,E:Ep<'s>>(i:&'p u8,s:&'s u8) where 's:'p,E:'p{let g=||{need::<'p,E::E>(i);};} trait Ep<'a>{type E;} fn need<'p,T:'p>(i:&'p u8){}",
            0,
        },
    });
}

test "rust.flow a type argument that only a bound names is well formed" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{
            "fn f<'a,'b>(x:&'a u8,k:fn(&u8)->&&'b u8)->M<&'a u8,fn(&u8)->&&'b u8>{mp(x,k)} struct M<A,F>(A,F); fn mp<A,B,F:FnMut(A)->B>(a:A,f:F)->M<A,F>{loop{}}",
            1,
        },
        .{
            "fn f<'a,'b:'a>(x:&'a u8,k:fn(&u8)->&&'b u8)->M<&'a u8,fn(&u8)->&&'b u8>{mp(x,k)} struct M<A,F>(A,F); fn mp<A,B,F:FnMut(A)->B>(a:A,f:F)->M<A,F>{loop{}}",
            0,
        },
        // What a bound says goes in is equal to what the function takes; a call passes a subtype.
        .{ "fn f<'a>(x:&'a u8){let c=|y:&'a u8|{}; st(c)} fn st<F:Fn(&'static u8)>(f:F){}", 1 },
        .{ "fn f<'a>(k:fn(&'a u8)){st(k)} fn st<F:Fn(&'static u8)>(f:F){}", 0 },
        .{ "fn f<'a,F:Fn(&'a u8)>(k:F){st(|y|k(y))} fn st<F:Fn(&'static u8)>(f:F){}", 0 },
        // `A` is free to be shorter where nothing names it.
        .{
            "fn f<'a,'b>(x:&'a u8,k:fn(&u8)->&&'b u8){mp(x,k);} struct M<A,F>(A,F); fn mp<A,B,F:FnMut(A)->B>(a:A,f:F)->M<A,F>{loop{}}",
            0,
        },
        .{
            "fn f<'a,I>(x:&'a u8,k:fn(&u8)->&I)->M<&'a u8,fn(&u8)->&I>{mp(x,k)} struct M<A,F>(A,F); fn mp<A,B,F:FnMut(A)->B>(a:A,f:F)->M<A,F>{loop{}}",
            1,
        },
        .{
            "fn f<'a,I:'a>(x:&'a u8,k:fn(&u8)->&I)->M<&'a u8,fn(&u8)->&I>{mp(x,k)} struct M<A,F>(A,F); fn mp<A,B,F:FnMut(A)->B>(a:A,f:F)->M<A,F>{loop{}}",
            0,
        },
    });
    // A gap is enough: blaze cannot yet say why.
    try sources(false, [_]struct { enum { refused }, []const u8, u16 }{
        .{ .refused, "fn f<'a>(s:&'a u8)->&'a u8{let g=|k:&'a u8,j:&u8|->&'a u8{j}; g(s,s)}", 521 },
        .{ .refused, "fn f<'a,'b>(){let c=||{let d=|x:&'a i32|->&'b i32{x};};}", 521 },
    });
}

test "rust.flow an object names one type for a member however many bounds name it" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{
            "fn f<'a,T>(s:&mut (dyn J<'a,T,Item=&'a mut T>+'a))->&'a mut T{s.next()} trait I{type Item;fn next(&mut self)->Self::Item;} trait J<'a,T:'a>:I<Item=&'a mut T>{}",
            0,
        },
    });
    try sources(false, [_]struct { enum { refused }, []const u8, u16 }{
        .{
            .refused,
            "fn f<'a,'b,T>(s:&mut (dyn J<'a,T,Item=&'a mut T>+'a))->&'b mut T{s.next()} trait I{type Item;fn next(&mut self)->Self::Item;} trait J<'a,T:'a>:I<Item=&'a mut T>{}",
            521,
        },
    });
}

test "rust.flow a reference in a signature says that all its object or function type names lives as long" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{
            "fn f<'a,G>(g:G)->K<'a,G>{h(g,&1)} fn h<'a,G>(g:G,c:&'a i32)->K<'a,G>{loop{}} struct K<'a,G>{g:G,o:&'a dyn Q<G>} trait Q<G>{}",
            0,
        },
        .{
            "fn f<'a,G>(g:G)->K<'a,G>{h(g,&1)} fn h<'a,G>(g:G,c:&'a i32)->K<'a,G>{loop{}} struct K<'a,G>{g:G,o:&'a fn(G)}",
            0,
        },
        .{ "fn f<'a,'b>(o:&'a fn(&'b i32),g:&'b i32)->&'a i32{g}", 0 },
        .{ "fn f<'a,'b>(o:&'a dyn for<'x> Q<&'b i32,&'x i32>,g:&'b i32)->&'a i32{g} trait Q<G,H>{}", 0 },
        .{ "fn f<'a,'b>(o:&'a fn(&'b i32),g:&'a i32)->&'b i32{g}", 1 },
    });
}

test "rust.flow a dropped field has the type that its projection stands for, and an array of unknown length may drop" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{
            "fn f(b:V<W>){} struct W; trait L{type S;} impl L for W{type S=O<i32>;} struct V<A:L>{s:A::S} impl<A:L> D for V<A>{fn release(&mut self){}} struct O<T>(T); impl<T> D for O<T>{fn release(&mut self){}}",
            0,
        },
        .{
            "fn f(a:R<P,u8>)->i32{match a{R::A(_)=>1,R::B(_)=>2}} enum R<T,E>{A(T),B(E)} const N:usize=2; struct P{a:[O;N]} struct O; impl D for O{fn release(&mut self){}}",
            0,
        },
    });
}

test "rust.flow a closure body means the lifetimes of the function around it by their names" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f<'a,'b>(s:&'a i32)->i32 {let c=||{let y:&'b i32=s; *y}; c()}", 1 },
        .{ "fn f<'a>(s:&'a i32)->i32 {let c=||{let y:&'a i32=s; *y}; c()}", 0 },
        .{ "fn f<'a:'b,'b>(s:&'a i32,t:&'b i32)->i32 {let c=||{let y:&'b i32=s; *y+*t}; c()}", 0 },
        .{ "fn f<'a:'b,'b>(s:&'a i32,t:&'b i32)->i32 {let c=||{let y:&'a i32=t; *y+*s}; c()}", 1 },
        .{ "fn f<'a,'b>(s:&'a i32,t:&'b &'a i32)->i32 {let c=||{let y:&'b i32=s; *y+**t}; c()}", 0 },
        .{ "fn f<'a,'b>(s:&'a i32,t:&'b i32)->i32 {let c=||{let d=||{let y:&'b i32=s; *y}; d()+*t}; c()}", 1 },
        .{ "fn f<'a,'b>(s:&'a i32,t:&'b i32)->i32 {let c=||{let d=||{let y:&'b i32=t; *y}; d()+*s}; c()}", 0 },
        .{ "fn f<'a>(s:&'a i32) {let c=||{let n=1; let y:&'a i32=&n; *y+*s}; c();}", 597 },
        .{ "fn f<'a>(s:&'a i32) {let c=|y:&'a i32|{*y+*s}; let n=1; c(&n);}", 597 },
        .{ "fn f<'a,'b>(s:&'a i32,t:&'b i32) {let c=||{g::<&'b i32>(s)}; c(); t;} fn g<T>(t:T){}", 1 },
        .{ "fn f<'a,'b>(s:&'a i32,t:&'b i32) {let c=||{g::<&'a i32>(s)}; c(); t;} fn g<T>(t:T){}", 0 },
        .{ "fn f<'a>(s:&'a i32) {let c=||{let y:&'static i32=s; *y}; c();}", 1 },
        .{ "fn f<'a,T>(s:&'a T)->&'a T {let c=||{let y:&'a T=s; y}; c()}", 0 },
        .{ "fn f<'x:'x,'a>(s:&'a V<'x>)->&'x i32{let c=||{let y:&'x i32=s.0; y}; c()} struct V<'x>(&'x i32);", 0 },
    });
}

test "rust.flow an object can be coerced to itself, and a wrapper goes through its last field" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f<'a,G>(o:&'a dyn Q<G>,g:G)->E<'a,G> {E(g,o)} trait Q<G>{} struct E<'a,G:'a>(G,&'a dyn Q<G>);", 0 },
        .{ "fn f<'a,'b>(o:&'b (dyn U+'a))->&'b (dyn U+'static) {o} trait U:V{} trait V:'static{}", 0 },
        .{ "fn f<'a,'b,'l>(o:&'b (dyn L<'l>+'a))->&'b (dyn L<'l>+'l) {o} trait L<'l>:'l{}", 0 },
        // A body that writes such an object owes it.
        .{ "fn f<'a>(x:&'a u8) {let o:P<dyn U+'a>;} struct P<T:?S>(*const T); trait U:'static{}", 1 },
        .{ "fn f<'a>(x:&'a u8) {let o:P<dyn U+'_>;} struct P<T:?S>(*const T); trait U:'static{}", 0 },
        // An object that binds one lifetime still owes the other.
        .{
            "fn f<'a,'l>(x:&'a u8,y:&'l u8) {let o:P<dyn for<'x> L<'x,'l>+'a>;} struct P<T:?S>(*const T); trait L<'x,'l>:'l{}",
            1,
        },
        .{
            "fn f<'a,'l:'a>(x:&'a &'l u8) {let o:P<dyn for<'x> L<'l,'x>+'a>;} struct P<T:?S>(*const T); trait L<'x,'l>:'l{}",
            0,
        },
        .{ "fn f<'a,'l>(o:&'a (dyn for<'x> L<'x,'l>+'a))->&'a (dyn for<'x> L<'x,'l>+'l) {o} trait L<'x,'l>:'l{}", 0 },
        .{
            "fn f<'a>(x:&'a u8) {let o:P<dyn M+'a>;} struct P<T:?S>(*const T); trait M:for<'x> L<'x>{} trait L<'l>:'l{}",
            0,
        },
        .{ "fn f<'a,'b>(o:&'b (dyn M+'a))->&'b (dyn M+'static) {o} trait M:for<'x> L<'x>{} trait L<'l>:'l{}", 1 },
        .{ "fn f<'a,G>(o:&'a mut (dyn Q<G>+'static))->&'a mut (dyn Q<G>+'a) {o} trait Q<G>{}", 0 },
        .{ "fn f<'a,'b>(o:&'b mut (dyn Q<&'a i32>+'b))->&'b mut (dyn Q<&'b i32>+'b) where 'a:'b {o} trait Q<G>{}", 1 },
        .{ "fn f<'a,'b>(o:&'a (dyn Q<i32>+'a),b:&'b i32)->&'a (dyn Q<i32>+'b) {o} trait Q<G>{}", 1 },
        .{
            "fn f<'a,T>(o:&'a V<V<N<&'a T>>>)->&'a V<V<dyn Q<&'a T>+'a>> {o} trait Q<G>{} struct V<T:?S>{n:i32,t:T} struct N<T>(T); impl<'a,T> Q<&'a T> for N<&'a T>{}",
            0,
        },
        .{
            "fn f<'a,'b,T>(o:&'a V<V<N<&'a T>>>)->&'a V<V<dyn Q<&'b T>+'a>> {o} trait Q<G>{} struct V<T:?S>{n:i32,t:T} struct N<T>(T); impl<'a,T> Q<&'a T> for N<&'a T>{}",
            1,
        },
        .{
            "fn f<'a,'b,T>(o:&'a W<&'b T,N<T>>)->&'a W<&'a T,dyn Q+'a> where 'b:'a {o} trait Q{} struct W<X,T:?S>{n:fn(X)->X,t:T} struct N<T>(T); impl<T> Q for N<T>{}",
            1,
        },
        .{
            "fn f<'c,C>(s:&'c i32,c:C)->C::R where C:U<<N<&'c i32> as J>::O> {N(s).d(c)} trait K<I>{type R;} trait U<I>:K<I>{} trait J:S{type O; fn d<C>(self,c:C)->C::R where C:U<Self::O>;} struct N<T>(T); impl<'x> J for N<&'x i32>{type O=&'x i32; fn d<C>(self,c:C)->C::R where C:U<Self::O>{loop{}}}",
            0,
        },
        .{
            "fn f<'c,'d,C>(s:&'c i32,c:C)->C::R where C:U<<N<&'d i32> as J>::O> {N(s).d(c)} trait K<I>{type R;} trait U<I>:K<I>{} trait J:S{type O; fn d<C>(self,c:C)->C::R where C:U<Self::O>;} struct N<T>(T); impl<'x> J for N<&'x i32>{type O=&'x i32; fn d<C>(self,c:C)->C::R where C:U<Self::O>{loop{}}}",
            1,
        },
    });
}

// Before the 2024 edition an opaque type may hold only the lifetimes that its bounds name.
test "rust.flow a bound of an opaque type can leave its lifetime out" {
    const names =
        " trait V<'a>{fn v(self)->i32;} impl<'a> V<'a> for &'a i32{fn v(self)->i32{*self}} struct L<'a>(&'a i32); trait X{type I;} impl<'a> X for &'a i32{type I=L<'a>;}";
    const run = @import("programs.zig").expectSourceIn;
    try run(
        .rust2021,
        "#[lang=\"copy\"] trait Copy{} #[lang=\"drop\"] trait Drop{fn drop(&mut self);} fn h(x:&i32)->impl V{x} fn f()->i32{let x=5; h(&x).v()}" ++ names,
        5,
    );
    try run(
        .rust2021,
        "#[lang=\"copy\"] trait Copy{} #[lang=\"drop\"] trait Drop{fn drop(&mut self);} fn h(x:&i32)->impl X<I=L>{x} fn f()->i32{let x=5; let y=h(&x); x}" ++ names,
        5,
    );
}

test "rust.flow an auto trait rests on an impl of another trait that no lifetime changes" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{
            "fn f<'a>(x:&'a i32) {let c=At(&raw const *x); need(c)} fn need<T:Sy>(t:T){} auto trait Sy{} struct At<T>(T); impl<T:Pr> Sy for At<T>{} trait Pr{} impl<T> Pr for *const T{}",
            0,
        },
        .{
            "fn f<'a>(x:&'a mut i32) {need(At(x))} fn need<T:Sy>(t:T){} auto trait Sy{} struct At<T>(T); impl<'p,T> Sy for At<T> where <Of<In<'p,T>> as Pr>::A:Sy{} struct In<'p,T>(&'p u8,T); struct Of<T>(T); trait Pr{type A;} impl<T> Pr for Of<T>{type A=T;}",
            0,
        },
        .{
            "fn f<'a>(x:&'a i32) {let c=At(W(x)); need(c)} fn need<T:Sy>(t:T){} auto trait Sy{} struct At<T>(T); impl<T:Pr> Sy for At<T>{} trait Pr{} struct W<'x>(&'x i32); impl<'x> Pr for W<'x>{}",
            0,
        },
        .{
            "fn f<'c,I,T>(p:I,v:&'c mut T) where I:It<O=T>{cw(v,|c|p.d(c))} struct Cs<'c,T>(&'c mut T); trait Cn<I>{type R;} impl<'c,T:'c> Cn<T> for Cs<'c,T>{type R=Cs<'c,T>;} trait It{type O; fn d<X:Cn<Self::O>>(self,c:X)->X::R;} fn cw<T,F:FnOnce(Cs<'_,T>)->Cs<'_,T>>(v:&mut T,f:F){}",
            0,
        },
        // No lifetime is written, so the repeated parameter is one type.
        .{
            "fn f(x:Li<Op<u8>,u8>,y:&u8) {let c=||{&x;y;}; need(c)} fn need<T:Sy>(t:T){} auto trait Sy{} struct Li<L,T>(*const u8,L,T); impl<L:Lk> Sy for Li<L,L::T> where L::T:Sy{} trait Lk{type T;} struct Op<T>(T); impl<T> Lk for Op<T>{type T=u8;} impl<'x,T:Sy> Sy for &'x T{}",
            0,
        },
        .{
            "fn f<T>(x:Li<Op<T>,u8>,y:&u8) {let c=||{&x;y;}; need(c)} fn need<T:Sy>(t:T){} auto trait Sy{} struct Li<L,T>(*const u8,L,T); impl<L:Lk> Sy for Li<L,L::T> where L::T:Sy{} trait Lk{type T;} struct Op<T>(T); impl<T> Lk for Op<T>{type T=u8;} impl<'x,T:Sy> Sy for &'x T{}",
            0,
        },
        .{
            "fn f<'a,X>(x:&'a Ay<X>) {need(At(x,&raw const *x))} fn need<T:Sy>(t:T){} auto trait Sy{} struct Ay<T>(T); struct At<H,T>(H,*const Ay<T>); impl<H:Lends<Ay<T>>,T> Sy for At<H,T>{} trait Lends<T>{} impl<T> Lends<T> for &T{}",
            0,
        },
        .{
            "fn f<'a>(x:&'a At<St<'a>>) {need(x)} fn need<T:Sy>(t:T){} auto trait Sy{} struct At<T:Gi>(T::V); trait Gi{type V;} struct St<'x>(&'x i32); impl<'x> Gi for St<'x>{type V=Pp<'x>;} struct Pp<'x>(&'x i32,*const i32); impl !Sy for *const i32{} impl<'x> Sy for Pp<'x>{}",
            0,
        },
    });
    try sources(false, [_]struct { enum { refused }, []const u8, u16 }{
        .{
            .refused,
            "fn f<'a>(x:&'a i32) {need(At(W(x)))} fn need<T:Sy>(t:T){} auto trait Sy{} struct At<T>(T); impl<'p,T> Sy for At<T> where <Of<In<'p,T>> as Pr>::A:Sy{} struct In<'p,T>(&'p u8,T); struct Of<T>(T); trait Pr{type A;} impl<T> Pr for Of<T>{type A=T;} struct W<'x>(&'x i32); impl Sy for W<'static>{}",
            1,
        },
        .{
            .refused,
            "fn f<'a>(x:&'a i32) {let c=At(W(x)); need(c)} fn need<T:Sy>(t:T){} auto trait Sy{} struct At<T>(T); impl<T:Pr> Sy for At<T>{} trait Pr{} struct W<'x>(&'x i32); impl Pr for W<'static>{}",
            1,
        },
        .{
            .refused,
            "fn f<'a>(x:&'a At<St<'a>>) {need(x)} fn need<T:Sy>(t:T){} auto trait Sy{} struct At<T:Gi>(T::V); trait Gi{type V;} struct St<'x>(&'x i32); impl<'x> Gi for St<'x>{type V=Pp<'x>;} struct Pp<'x>(&'x i32,*const i32); impl !Sy for *const i32{} impl Sy for Pp<'static>{}",
            1,
        },
    });
}

test "rust.flow an auto trait that an item declares still pays what the impl of the item asks" {
    const items =
        " fn need<T:Sy>(_t:T){} auto trait Sy{} trait Param{type State:Sy;} struct Q<D>(D); struct St<D>(D); impl<D:Sy+'static> Param for Q<D>{type State=St<D>;} struct Sys<P:Param>{s:P::State,n:u8} struct Shared{s:Sys<Q<&'static u8>>}";
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f(x:Shared) {need(x)}" ++ items, 0 },
        .{ "fn f(x:Shared) {need(move ||{&x;})}" ++ items, 0 },
        .{ "fn f(x:Sys<Q<&'static u8>>,y:&u8) {need((x,y))}" ++ items, 0 },
    });
    try sources(false, [_]struct { enum { refused }, []const u8, u16 }{
        .{ .refused, "fn f<'a>(x:Sys<Q<&'a u8>>) {need(x)}" ++ items, 1 },
    });
}

test "rust.flow a closure's call lifetime is owed to the body around it through what outlives it" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{
            "fn f<W:Fn(i32)>(w:W) {sc(|s|sp(s,||w(1)))} struct Sc<'s,'e:'s>(fn(&'s i32)->&'s i32,fn(&'e i32)->&'e i32); fn sc<'e,F,T>(f:F)->T where F:for<'s> FnOnce(&'s Sc<'s,'e>)->T{loop{}} fn sp<'s,'e,F:FnOnce()+'s>(s:&'s Sc<'s,'e>,f:F){}",
            0,
        },
        .{
            "fn f<W:Fn(i32)>(w:W) {sc(|s|sh(|t|sp(s,move||{let x=t;})))} struct Sc<'s,'e:'s>(fn(&'s i32)->&'s i32,fn(&'e i32)->&'e i32); fn sc<'e,F,T>(f:F)->T where F:for<'s> FnOnce(&'s Sc<'s,'e>)->T{loop{}} fn sp<'s,'e,F:FnOnce()+'s>(s:&'s Sc<'s,'e>,f:F){} fn sh<F:FnMut(i32)>(f:F){}",
            0,
        },
        .{
            "fn f(w:&i32) {sc(|s|sh(|t|sp(s,||{let x=w;})))} struct Sc<'s,'e:'s>(fn(&'s i32)->&'s i32,fn(&'e i32)->&'e i32); fn sc<'e,F,T>(f:F)->T where F:for<'s> FnOnce(&'s Sc<'s,'e>)->T{loop{}} fn sp<'s,'e,F:FnOnce()+'s>(s:&'s Sc<'s,'e>,f:F){} fn sh<F:FnMut(i32)>(f:F){}",
            0,
        },
        .{
            "fn f(w:&i32) {sc(|s|{let q=1; sp(s,||{let x=&q;})})} struct Sc<'s,'e:'s>(fn(&'s i32)->&'s i32,fn(&'e i32)->&'e i32); fn sc<'e,F,T>(f:F)->T where F:for<'s> FnOnce(&'s Sc<'s,'e>)->T{loop{}} fn sp<'s,'e,F:FnOnce()+'s>(s:&'s Sc<'s,'e>,f:F){}",
            373,
        },
        .{
            "fn f(w:i32) {sc(|s|sp(s,||{let x=&w;}))} struct Sc<'s,'e:'s>(fn(&'s i32)->&'s i32,fn(&'e i32)->&'e i32); fn sc<F,T>(f:F)->T where F:for<'s> FnOnce(&'s Sc<'s,'static>)->T{loop{}} fn sp<'s,'e,F:FnOnce()+'s>(s:&'s Sc<'s,'e>,f:F){}",
            373,
        },
        .{
            "fn f<'e>(o:&Oo<'e>,w:&'e i32) {let k=1; o.go(|s|sp(s,||{let x=&k;}))} struct Oo<'e>(fn(&'e i32)->&'e i32); impl<'e> Oo<'e>{fn go<F:for<'s> FnOnce(&'s Sc<'s,'e>)>(&self,f:F){}} struct Sc<'s,'e:'s>(fn(&'s i32)->&'s i32,fn(&'e i32)->&'e i32); fn sp<'s,'e,F:FnOnce()+'s>(s:&'s Sc<'s,'e>,f:F){}",
            373,
        },
        // rustc also refuses this one, as E0521 and E0597: it blames the lifetime of `Sc` first.
        .{
            "fn f(w:&i32) {sc(|s|sp(s,||{let x=w;}))} struct Sc<'s>(fn(&'s i32)->&'s i32); fn sc<F:for<'s> FnOnce(&'s Sc<'s>)>(f:F){} fn sp<'s,F:FnOnce()+'s>(s:&'s Sc<'s>,f:F){}",
            373,
        },
    });
}

test "rust.flow the temporaries of a matched value live as long as the statement" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{
            "fn f(s:&str) {w(&match h(s).get(){O::A(x)=>x,O::B=>return})} struct W<'a>(&'a str); fn h<'a>(s:&'a str)->W<'a>{W(s)} enum O<T>{A(T),B} impl<'a> W<'a>{fn get(&self)->O<&str>{O::B}} fn w(q:&&str){}",
            0,
        },
        .{
            "fn f(s:&str) {u(match h(s).get(){O::A(x)=>x,O::B=>\"\"})} struct W<'a>(&'a str); fn h<'a>(s:&'a str)->W<'a>{W(s)} enum O<T>{A(T),B} impl<'a> W<'a>{fn get(&self)->O<&str>{O::B}} fn u(q:&str){}",
            0,
        },
        .{
            "fn f(s:&str,b:bool) {u(match b{true=>h(s).get(),false=>\"\"})} struct W<'a>(&'a str); fn h<'a>(s:&'a str)->W<'a>{W(s)} impl<'a> W<'a>{fn get(&self)->&str{\"\"}} fn u(q:&str){}",
            716,
        },
        .{
            "fn f() {let mut v=1; t(match G(&mut v).n(){x=>x},&v)} struct G<'a>(&'a mut i32); impl<'a> G<'a>{fn n(&self)->i32{1}} impl<'a> D for G<'a>{fn release(&mut self){}} fn t(a:i32,b:&i32){}",
            502,
        },
        .{
            "fn f(s:&str) {let x=match h(s).get(){O::A(x)=>x,O::B=>\"\"}; u(x)} struct W<'a>(&'a str); fn h<'a>(s:&'a str)->W<'a>{W(s)} enum O<T>{A(T),B} impl<'a> W<'a>{fn get(&self)->O<&str>{O::B}} fn u(q:&str){}",
            716,
        },
    });
}

test "rust.flow a let in a match guard binds for the arm, and ends before the bindings of the pattern" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{
            "fn f(o:O<i32>)->i32 {match o{O::A(x) if let O::A(y)=g(&x)=>x+*y,O::A(x) if let O::A(y)=n(x) && y>x=>y,_=>0}} enum O<T>{A(T),B} fn g(x:&i32)->O<&i32>{O::A(x)} fn n(x:i32)->O<i32>{O::B}",
            0,
        },
        .{
            "fn f(o:O<Own>) {match o{O::A(x) if let O::A(y)=g(&x)=>{t(x); u(y)},_=>{}}} enum O<T>{A(T),B} struct Own(i32); fn g(x:&Own)->O<&i32>{O::B} fn t(x:Own){} fn u(y:&i32){}",
            505,
        },
        .{
            "fn f<'a>(o:O<Slot<'a>>) {match o{O::A(mut x) if let O::A(y)=n()=>{x.put(&y);},_=>{}}} enum O<T>{A(T),B} struct Slot<'a>(&'a i32); impl<'a> D for Slot<'a>{fn release(&mut self){}} impl<'a> Slot<'a>{fn put(&mut self,x:&'a i32){}} fn n()->O<i32>{O::B}",
            597,
        },
        .{
            "fn f(s:&str) {match 1{x if let O::A(y)=h(s).get()=>u(y),_=>{}}} struct W<'a>(&'a str); fn h<'a>(s:&'a str)->W<'a>{W(s)} enum O<T>{A(T),B} impl<'a> W<'a>{fn get(&self)->O<&str>{O::B}} fn u(q:&str){}",
            0,
        },
        .{
            "fn f(o:O<Own>) {match o{O::A(x) if let O::A(y)=k(x)=>{t(x)},_=>{}}} enum O<T>{A(T),B} struct Own(i32); fn k(x:Own)->O<i32>{O::B} fn t(x:Own){}",
            507,
        },
    });
}

test "rust.flow a guard sees what a binding will move through a shared reference" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{
            "fn f(o:O<Own>,b:bool) {match o{O::A(x) if k(x)=>{},_=>{}}} enum O<T>{A(T),B} struct Own(i32); fn k(x:Own)->bool{true}",
            507,
        },
        .{
            "fn f(o:Own) {match o{Own(1)=>{},x if {(||{k(x)})(); false}=>{},_=>{}}} struct Own(i32); fn k(x:Own)->bool{true}",
            507,
        },
        .{ "fn f(o:Own) {match o{mut x if k(&mut x)=>{},_=>{}}} struct Own(i32); fn k(x:&mut Own)->bool{true}", 596 },
        .{ "fn f(o:Own) {match o{mut x if {x=Own(1); false}=>{},_=>{}}} struct Own(i32);", 594 },
        .{
            "fn f(o:Own)->Own {match o{x if k(&x) && x.0>0=>x,Own(1) if o.0>1=>o,mut y=>{y.0=2; y}}} struct Own(i32); fn k(x:&Own)->bool{true}",
            0,
        },
    });
}

test "rust.flow a guard runs for each alternative that matches" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f(p:(i32,i32))->i32 {match p{(x,_)|(_,x) if x>3=>x,_=>0}}", 0 },
        .{ "fn f(p:(Own,Own))->Own {match p{(x,_)|(_,x) if x.0>3=>x,(a,_)=>a}} struct Own(i32);", 0 },
        .{
            "fn f(p:(Own,Own))->Own {match p{(x,_)|(_,x) if x.0>3=>{t(p.0); x},(a,_)=>a}} struct Own(i32); fn t(x:Own){}",
            382,
        },
        .{ "fn f(p:(Own,Own)) {match p{(x,_)|(_,x) if k(x)=>{},_=>{}}} struct Own(i32); fn k(x:Own)->bool{true}", 507 },
        .{
            "fn f(p:(i32,i32),o:Own) {match p{(x,_)|(_,x) if k(o)=>{},_=>{}}} struct Own(i32); fn k(x:Own)->bool{true}",
            382,
        },
        .{
            "fn f(p:(i32,i32),o:Own) {match p{(1,_)|(_,2) if k(o)=>{},_=>{}}} struct Own(i32); fn k(x:Own)->bool{true}",
            382,
        },
        .{ "fn f(p:i32,o:Own) {match p{1|2 if k(o)=>{},_=>{}}} struct Own(i32); fn k(x:Own)->bool{true}", 382 },
        .{ "fn f(p:i32,o:Own) {match p{1 if k(o)=>{},_=>{}}} struct Own(i32); fn k(x:Own)->bool{true}", 0 },
        .{ "fn f(p:i32)->i32 {let y; match p{1..=3|7 if {y=p; y>2}=>1,_=>0}}", 384 },
        .{ "fn f(p:(i32,i32),c:bool,o:Own) {match p{(1,_)|(_,2) if let y=o && c=>(),_=>()}} struct Own(i32);", 382 },
        .{ "fn f(p:(i32,i32),c:bool,o:Own) {match p{(1,_)|(_,2) if c && let y=o=>(),_=>()}} struct Own(i32);", 0 },
        .{ "fn f(p:(i32,i32),o:Own)->Own {match p{(1,_)|(_,2) if let y=o=>y,_=>Own(1)}} struct Own(i32);", 0 },
        .{ "fn f(p:(i32,i32))->&'static i32 {match p{(1,_)|(_,2) if let y=&p.0=>y,_=>&1}}", 515 },
        .{
            "fn f(p:O<Own>)->i32 {match p{O::A(_)|O::B(_) if {let q=&p; true}=>1,_=>0}} struct Own(i32); enum O<T>{A(T),B(T),E}",
            0,
        },
        .{
            "fn f(p:(O<i32>,O<i32>))->i32 {match p{(O::A(x)|O::B(x),O::A(y)|O::B(y)) if x>y=>x,_=>0}} enum O<T>{A(T),B(T),E}",
            0,
        },
        .{
            "fn f(p:(O<&str>,i32))->&str {match p{(O::A(x)|O::B(x),1|2) if l(x)=>x,_=>\"\"}} enum O<T>{A(T),B(T),E} fn l(x:&str)->bool{true}",
            0,
        },
    });
}

test "rust.flow a parameter may be any pattern" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f(ref s:Own,ref mut n:i32,x@(a,_):(i32,i32))->i32 {*n=x.1+a; s.0+*n} struct Own(i32);", 0 },
        .{ "fn f(ref s:Own) {let y=s; t(*y);} struct Own(i32); fn t(x:Own){}", 507 },
        .{ "fn f(ref s:Own)->&'static Own {s} struct Own(i32);", 515 },
        .{ "fn f()->i32 {let g=|ref s:Own,x:i32| s.0+x; g(Own(1),2)} struct Own(i32);", 0 },
    });
}

test "rust.flow a closure that casts a reference to a pointer borrows what it points at" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{
            "fn f(x:&mut i32) {let _=||{let mut p=x as *mut i32; g(&mut p)}; h(x);} fn g(p:&mut *mut i32){} fn h(x:&mut i32){}",
            0,
        },
        .{ "fn f(x:&mut i32)->i32 {let c=||{let _p=x as *const i32;}; let n=*x; c(); n}", 0 },
        .{ "fn f(x:&mut i32) {let mut c=||{let _p=x as *mut i32;}; h(x); c();} fn h(x:&mut i32){}", 501 },
        .{ "fn f(x:&mut i32) {let c=move||{let _p=x as *mut i32;}; h(x);} fn h(x:&mut i32){}", 382 },
    });
}

test "rust.flow a pointer to an object goes to one with a shorter bound" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f<'a,X>(p:*mut (dyn T<O=X>+'a)) {g(p)} trait T{type O;} fn g<'b,X>(p:*mut (dyn T<O=X>+'b)){}", 0 },
        .{ "fn f<'a,'b>(p:*mut (dyn T+'a))->*mut (dyn T+'b) where 'a:'b {p} trait T{}", 0 },
        .{ "fn f<'a,'b>(p:*const (dyn T+'a))->*const (dyn T+'b) where 'a:'b {p} trait T{}", 0 },
        .{ "fn f<'a,'b>(p:*mut (dyn T+'a))->*mut (dyn T+'b) {p} trait T{}", 1 },
        .{ "fn f<'a,'b>(p:*mut *mut (dyn T+'a))->*mut *mut (dyn T+'b) where 'a:'b {p} trait T{}", 1 },
    });
}

test "rust.flow a function pointer without lifetimes is 'static" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{
            "fn f()->i32 {h(P(k as fn(i32)->i32)).0(1)} struct P<F>(F); trait T{} impl<F:G+'static> T for P<F>{} trait G{} impl<R> G for fn(R)->R{} fn h<X:T>(x:X)->X{x} fn k(x:i32)->i32{x}",
            0,
        },
        .{
            "fn f<A:'static>(x:fn(A)->A) {h(P(x))} struct P<F>(F); trait T{} impl<F:'static> T for P<F>{} fn h<X:T>(x:X){}",
            0,
        },
        .{ "fn f<A>(x:fn(A)->A) {h(P(x))} struct P<F>(F); trait T{} impl<F:'static> T for P<F>{} fn h<X:T>(x:X){}", 1 },
        .{
            "fn f<'a>(x:fn(&'a i32)) {h(P(x))} struct P<F>(F); trait T{} impl<F:'static> T for P<F>{} fn h<X:T>(x:X){}",
            0,
        },
    });
}

test "rust.flow function pointers with unlike binders are one where each takes what the other is given" {
    const n = " struct Hs<T>(T); struct Hc<T>(*mut T);";
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f(x:Hs<for<'a,'b> fn(&'a u8,&'b u8)>)->Hs<for<'a> fn(&'a u8,&'a u8)> {x}" ++ n, 0 },
        .{ "fn f(x:Hs<for<'a> fn(&'a u8,&'a u8)>)->Hs<for<'a,'b> fn(&'a u8,&'b u8)> {x}" ++ n, 0 },
        // Where the types have to be equal, being subtypes of each other is not enough. The order of a binder is no
        // part of it.
        .{ "fn f(x:Hc<for<'a> fn(&'a u8,&'a u8)>)->Hc<for<'a> fn(&'a u8,&'a u8)> {x}" ++ n, 0 },
        .{ "fn f(x:Hc<for<'a,'b> fn(&'a u8,&'b u8)>)->Hc<for<'a,'b> fn(&'b u8,&'a u8)> {x}" ++ n, 0 },
        .{ "fn f(x:Hc<for<'a> fn(&'a u8,&'a u8)>)->Hc<for<'a,'b> fn(&'a u8,&'b u8)> {x}" ++ n, 308 },
        .{ "fn f(x:Hc<for<'a,'b> fn(&'a u8,&'b u8)>)->Hc<for<'a> fn(&'a u8,&'a u8)> {x}" ++ n, 308 },
        .{ "fn f(x:Hs<for<'a> fn(&'a u8,&'a u8)->&'a u8>)->Hs<for<'a,'b> fn(&'a u8,&'b u8)->&'a u8> {x}" ++ n, 308 },
        .{ "fn f(x:Hc<for<'a,'b> fn(&'a u8,&'b u8)->&'a u8>)->Hc<for<'a> fn(&'a u8,&'a u8)->&'a u8> {x}" ++ n, 308 },
        // Its binder does not say that `'a` and `'b` are one, though a caller could only ever give it one.
        .{
            "fn f(x:for<'a,'b> fn(Hc<&'a &'b u8>,Hc<&'b &'a u8>,Hc<&'a u8>))->for<'a,'b> fn(Hc<&'a &'b u8>,Hc<&'b &'a u8>,Hc<&'b u8>) {x}" ++ n,
            308,
        },
        .{ "fn f<'x>(x:fn(&'x u8))->for<'a,'b> fn(&'a u8) {x}" ++ n, 308 },
        // The lifetimes that a const block may choose do not make up for it.
        .{
            "fn f<'x>(_:&'x u8) {const{let _p:for<'a> fn(&'a u8)->&'a u8=mk::<'x>();}} const fn mk<'x>()->for<'b> fn(&'b u8)->&'x u8{loop{}}" ++ n,
            308,
        },
    });
    try sources(false, [_]struct { void, []const u8, u16 }{
        .{ {}, "fn f(x:Hc<for<'a> fn(&'a u8)>)->Hc<fn(&'static u8)> {x}" ++ n, 308 },
        .{
            {},
            "fn f(x:&dyn for<'a> Tw<&'a u8,&'a u8>)->&dyn for<'a,'b> Tw<&'a u8,&'b u8> {x} trait Tw<A,B>{}" ++ n,
            308,
        },
    });
}

test "rust.flow a function that returns what its parameters say is a parser for any lifetime" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{
            "fn f<I:T,E>() {v(any::<I,E>)} trait T{type K;} enum R<A,B>{A(A),B(B)} fn any<I:T,E>(i:&mut I)->R<I::K,E>{loop{}} trait P<I,O,E>{} impl<F:FnMut(&mut I)->R<O,E>,I,O,E> P<I,O,E> for F{} fn v<I,O,E,X:P<I,O,E>>(x:X){}",
            0,
        },
        .{
            "fn f<I,E>() {v(any::<I,E>)} enum R<A,B>{A(A),B(B)} fn any<I,E>(i:&mut I)->R<I,E>{loop{}} trait P<I,O,E>{} impl<F:FnMut(&mut I)->R<O,E>,I,O,E> P<I,O,E> for F{} fn v<I,O,E,X:P<I,O,E>>(x:X){}",
            0,
        },
        .{
            "fn f<'a>() {v(any::<'a>)} fn any<'x:'x>(i:&mut i32)->&'x i32{loop{}} trait P{} impl<F:FnMut(&mut i32)->&'static i32> P for F{} fn v<X:P>(x:X){}",
            1,
        },
    });
}

test "rust.flow a call whose result needs a parameter to be 'static finds that in its inputs" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{
            "fn f<T>(t:T,s:&W<T>)->W<T> {W::<T>::new(t)} struct W<T:'static>(T); impl<T> W<T>{fn new(t:T)->W<T>{W(t)}}",
            0,
        },
        .{ "fn f<T>(t:T) {W::<T>::new(t);} struct W<T:'static>(T); impl<T> W<T>{fn new(t:T)->W<T>{W(t)}}", 1 },
        .{
            "fn f<T>(t:T,s:&W<T>)->*const T {W::<T>::p(s)} struct W<T:'static>(T); impl<T> W<T>{fn p(s:&W<T>)->*const T{&s.0}}",
            0,
        },
        .{
            "fn f<'a>(t:&'a i32) {W::<&'a i32>::new(t);} struct W<T:'static>(T); impl<T> W<T>{fn new(t:T)->W<T>{W(t)}}",
            1,
        },
        .{
            "fn f<X:I,F,T>(x:X,op:F)->R<T,<X::O as Q>::E> where F:FnOnce(&mut N<X::O>)->R<T,<X::O as Q>::E> {N::decode(x,op)} trait Q{type E;} trait I{type O:Q;} enum R<A,B>{A(A),B(B)} struct N<'a,X:'a>(&'a mut X); impl<'a,X:Q+'a> N<'a,X>{fn decode<J:I<O=X>,F:FnOnce(&mut N<X>)->R<T,X::E>,T>(i:J,f:F)->R<T,X::E>{loop{}}}",
            0,
        },
    });
}

test "rust.flow a function as a pointer owes nothing about the lifetimes that its binder names" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{
            "fn f<I,T>()->fn(&[T])->&W<I,[T]> {k} struct W<I,T:?S>(*const I,T); fn k<I,T>(x:&[T])->&W<I,[T]>{loop{}}",
            0,
        },
        .{
            "fn f<I,T>()->M<fn(&[T])->&W<I,[T]>> {M(k)} struct M<F>(F); struct W<I,T:?S>(*const I,T); fn k<I,T>(x:&[T])->&W<I,[T]>{loop{}}",
            0,
        },
        .{ "fn f<'a,T>() {let p:fn()->*const &'a T=k::<'a,T>;} fn k<'x:'x,T>()->*const &'x T{loop{}}", 1 },
    });
}

test "rust.flow in a closure, a projection's own bound holds beside what the function was promised" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{
            "fn f<'i,X:Nt<'i>>(x:&&X::Ty){ap(x,|y|y.id())} trait Nd<'i>:'i{fn id(&self);} trait Nt<'i>{type Ty:?S+Nd<'i>;} fn ap<T:?S,F:Fn(&&T)>(x:&&T,f:F){}",
            0,
        },
    });
}

test "rust.flow try_as_dyn ties the object lifetime to the requested lifetime in both directions" {
    const solve = @import("solve.zig");
    const defs =
        " #[lang=\"sized\"] trait S{} #[lang=\"try_as_dyn\"] trait Marker<'a>{} trait Q{} fn need<'a,T:?S+Marker<'a>>(){}";
    try t.expect(try solve.accepts("fn f<'a>(){need::<'a,dyn Q+'a>()}" ++ defs));
    try t.expect(try solve.accepts("fn f(){need::<dyn Q>()}" ++ defs));
    for ([_][]const u8{
        "fn f<'a>(){need::<'a,dyn Q+'static>()}" ++ defs,
        "fn f<'a>(){need::<'static,dyn Q+'a>()}" ++ defs,
    }) |text| {
        try t.expect(try solve.goals(text) != 0);
        try t.expect(!try solve.accepts(text));
    }
}

test "rust.flow the metadata of a thin pointer relates no lifetimes" {
    const m =
        " trait Q{} #[lang=\"pointee_trait\"] trait Pt{#[lang=\"metadata_type\"] type Meta;} fn thin<T:Pt<Meta=()>>(x:T,y:T){}";
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f<'a,'b>(x:*mut &'b mut (dyn Q+'a),y:*mut &'b mut (dyn Q+'a)){thin(x,y)}" ++ m, 0 },
        .{ "fn f<'a,'b>(x:&'a &'b i32,y:&'a &'b i32){thin::<&'a &'b i32>(x,y)}" ++ m, 0 },
        .{ "fn f<'a,'b>(x:*mut &'a i32,y:*mut &'b i32){thin(x,y)}" ++ m, 1 },
    });
}

test "rust.flow many independent higher-ranked callbacks keep the caller's obligations" {
    // Each conversion binds twelve independent lifetimes. T ties the signature to the body.
    const bind = "let _:fn(&T,&T,&T,&T,&T,&T,&T,&T,&T,&T,&T,&T) = step::<T>;";
    const calls = comptime blk: {
        var text: [200 * bind.len]u8 = undefined;
        for (0..200) |i| @memcpy(text[i * bind.len ..][0..bind.len], bind);
        break :blk text;
    };
    const body = "{" ++ &calls ++ "x} fn step<T>(_:&T,_:&T,_:&T,_:&T,_:&T,_:&T,_:&T,_:&T,_:&T,_:&T,_:&T,_:&T){}";
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f<'a:'b, 'b:'c, 'c, T>(x:&'a u8)->&'c u8" ++ body, 0 },
        .{ "fn f<'a, 'b, T>(x:&'a u8)->&'b u8" ++ body, 1 },
    });
}

test "rust.flow a projection that names a pointer's binder has its value once that is open" {
    const m =
        " trait Cv{type In;} impl<T> Cv for T{type In=T;} fn k<'x>(a:<&'x i32 as Cv>::In){} fn st<'x>(a:<&'x i32 as Cv>::In,b:&'x i32)-><&'x i32 as Cv>::In{a}";
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f() {let p:fn(&i32)=k;}" ++ m, 0 },
        .{ "fn f<'a>(x:&'a i32) {let p:fn(<&i32 as Cv>::In)=k; p(x)}" ++ m, 0 },
        .{ "fn f<'a>(x:&'a i32)->&'a i32 {let p:for<'y> fn(&'y i32,&'y i32)->&'y i32=st; p(x,x)}" ++ m, 0 },
        .{ "fn f<'a>(x:&'a i32)->&'static i32 {let p:for<'y> fn(&'y i32,&'y i32)->&'y i32=st; p(x,x)}" ++ m, 1 },
    });
}

test "rust.flow a bound hides the impl that would give a projection its value" {
    const m =
        " struct Da; struct Vs<T>(T); trait Al<X>{type Bf;} impl<X> Al<X> for Da{type Bf=Vs<X>;} trait Ad<Y>{type O; fn ad(self,y:Y)->Self::O;} struct Mx<X,B>(X,B); impl<'b,X,B,G> Ad<&'b Mx<X,G>> for Mx<X,B> where Da:Al<X,Bf=B>{type O=Mx<X,B>; fn ad(self,y:&'b Mx<X,G>)->Mx<X,B>{loop{}}}";
    try sources(false, [_]struct { []const u8, u16 }{
        .{
            "fn f<'a,X>(x:Mx<X,<Da as Al<X>>::Bf>,y:&'a Mx<X,<Da as Al<X>>::Bf>)->Mx<X,<Da as Al<X>>::Bf> where Da:Al<X> {x.ad(y)}" ++ m,
            0,
        },
    });
}

test "rust.flow a closure asks for less than a lifetime of its own call has" {
    const m = " struct Md<'a>{n:&'a i32} fn put<T>(_:&mut T,_:T){}";
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f<'a>(x:&'a Md<'a>,z:&'a i32){let mut o=z; let mut t=|m:&'a Md|{put(&mut o,m.n);}; t(x)}" ++ m, 0 },
        .{
            "fn f<'a>(x:&'a Md<'a>,z:&'static i32)->&'static i32{let mut o=z; let mut t=|m:&'a Md|{put(&mut o,m.n);}; t(x); o}" ++ m,
            1,
        },
    });
}

test "rust.flow a let checks its written type where the pattern keeps no value" {
    const m = " fn g<'b>(x:&'b i32)->&'b i32{x} enum Q<T>{A(T),B}";
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f<'a>(x:&'a i32){let _:&'a i32=g(x);}" ++ m, 0 },
        .{ "fn f<'a>(x:&'a i32){let _:&'static i32=g(x);}" ++ m, 1 },
        .{ "fn f<'a>(x:Q<&'a i32>){let Q::A(_y):Q<&'a i32>=x else{return};}" ++ m, 0 },
        .{ "fn f<'a>(x:Q<&'a i32>){let Q::A(_y):Q<&'static i32>=x else{return};}" ++ m, 1 },
    });
}

test "rust.flow a projection in a field says what its trait and its value need" {
    const by_trait =
        " enum Q<'a,T:P<'a,X>,X>{N,F(T::V),R(&'a i32)} trait P<'a,X> where X:'a{type V:'a;} struct W<'a,X>(&'a Q<'a,W<'a,X>,X>); impl<'a,X> P<'a,X> for W<'a,X>{type V=&'a i32;} fn mk<'a,X>()->W<'a,X>{loop{}}";
    const by_value =
        " trait R{type V;} trait H<X>{type O;} struct U; impl<X:R> H<X> for U{type O=X::V;} struct E<'b,T>(&'b T); struct G<'b,X,Y:H<X>>{f:E<'b,Y::O>,p:fn(Y)} impl<X> R for (X,){type V=X;} fn mk<'b,X:R>()->G<'b,X,U>{loop{}}";
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f<'a,X>()->W<'a,X>{mk()}" ++ by_trait, 0 },
        .{ "fn f<'a,'b>(x:&'a i32,y:&'b i32){let _z=mk::<'a,&'b i32>();}" ++ by_trait, 1 },
        .{ "fn f<'b,X:R>()->G<'b,X,U>{mk()}" ++ by_value, 0 },
        .{ "fn f<'a,'b>(x:&'a i32,y:&'b i32){let _z=mk::<'a,(&'b i32,)>();}" ++ by_value, 1 },
    });
}

test "rust.flow a closure hands on what a projection with lifetimes in it owes" {
    const more =
        " trait V<'a>:S{type O:'a;} fn sa<'a,T:'a>(_:&'a i32,_:T){} fn once<T,F:FnOnce(T)>(t:T,f:F){f(t)} fn see<T,F:for<'x> FnOnce(&'x T)->&'x i32>(_:&T,_:F){} trait Rd{fn rd(&self)->&i32;}";
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f<'d,T:V<'d>>(m:T::O,e:&'d i32){once(m,|n|sa::<'d,T::O>(e,n))}" ++ more, 0 },
        .{ "fn f<'d,'e,T:V<'d>>(m:T::O,e:&'e i32){once(m,|n|sa::<'e,T::O>(e,n))}" ++ more, 1 },
        .{ "fn f<'d,T:V<'d>>(m:&T::O) where T::O:Rd{see(m,|n|n.rd())}" ++ more, 0 },
    });
}

test "rust.flow a reference in what a closure captured says that a projection with lifetimes lasts as long" {
    const more =
        " trait Tr<'a>{type C;} trait De<'a>{type D:'a;} struct R<'a,'p,I:Tr<'a>>(&'p mut I::C,&'a i32); impl<'a,'p,I:Tr<'a>> R<'a,'p,I>{fn one(&mut self){}} struct Q<'a,'p,I:De<'a>>(&'p mut I::D,&'a i32); impl<'a,'p,I:De<'a>> Q<'a,'p,I>{fn one(&mut self){}}" ++
        " fn run<F:FnOnce()>(f:F){f()} fn w<'p,T:'p>(_:&'p i32,_:T){} fn st<T:'static>(_:T){}";
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f<'a,I:Tr<'a>>(x:&mut R<'a,'_,I>){run(||x.one())}" ++ more, 0 },
        .{ "fn f<'a,I:Tr<'a>>(x:&mut R<'a,'_,I>){run(||run(||x.one()))}" ++ more, 0 },
        .{ "fn f<'a,I:De<'a>>(x:&mut Q<'a,'_,I>){run(||x.one())}" ++ more, 0 },
        .{ "fn f<'a,'p,I:Tr<'a>>(y:&'p i32,x:I::C){run(move||w::<'p,I::C>(y,x))}" ++ more, 1 },
        .{ "fn f<'a,'p,I:Tr<'a>+'p>(y:&'p i32,x:I::C){run(move||w::<'p,I::C>(y,x))}" ++ more, 1 },
        .{ "fn f<'a:'p,'p,I:Tr<'a>+'p>(y:&'p i32,x:I::C){run(move||w::<'p,I::C>(y,x))}" ++ more, 0 },
        .{ "fn f<'a,'p,I:Tr<'a>>(y:&'p i32,x:I::C) where I::C:'p{run(move||w::<'p,I::C>(y,x))}" ++ more, 0 },
        .{ "fn f<'a,I:Tr<'a>>(x:I::C){run(move||st::<I::C>(x))}" ++ more, 1 },
        .{ "fn f<'a,'p,I:De<'a>>(y:&'p i32,x:I::D){run(move||w::<'p,I::D>(y,x))}" ++ more, 1 },
        .{ "fn f<'a:'p,'p,I:De<'a>>(y:&'p i32,x:I::D){run(move||w::<'p,I::D>(y,x))}" ++ more, 0 },
        .{ "fn f<'a,I:De<'a>>(x:I::D){run(move||st::<I::D>(x))}" ++ more, 1 },
    });
}

test "rust.flow a closure's written object names a lifetime of the function" {
    const more = " trait V<'a>{} fn need<'r,F:Fn(&mut dyn V<'r>)>(_:F){}";
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f<'r>(_:&'r i32){let g=|_:&mut dyn V<'r>|{};need::<'r,_>(g)}" ++ more, 0 },
        .{ "fn f<'r>(_:&'r i32){let g=|_:&mut dyn V<'r>|{};need::<'static,_>(g)}" ++ more, 1 },
    });
}

test "rust.flow an opaque type says what holds for its own items" {
    const more =
        " trait Q<'d>{} trait P<'d>{type Out;} trait It<'d>:P<'d,Out:Q<'d>>{} trait En<'d>{fn item(self)->impl It<'d>;} fn need<'d,T:It<'d>>(_:T){} fn end<'d,T:P<'d>>(_:T) where T::Out:Q<'d>{}";
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f<'d,V:En<'d>>(v:V){end::<'d,_>(v.item())}" ++ more, 0 },
        .{ "fn f<'d,V:En<'d>>(v:V){end::<'static,_>(v.item())}" ++ more, 1 },
    });
}

test "rust.flow a lifetime that an object in a closure's parameter leaves out is one for all calls" {
    const items =
        " trait RS{} impl RS for u8{} impl RS for &u8{} struct Bx<T:?S>(*const T); fn nw<'a>(x:&'a u8)->Bx<dyn RS+'a>{loop{}} fn t0<C,F:FnMut(C)->C>(f:F,c:C)->C{loop{}}";
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f(s:Bx<dyn RS>)->Bx<dyn RS>{let f=|s:Bx<dyn RS>|s; f(s)}" ++ items, 0 },
        .{ "fn f(s:Bx<dyn RS>)->Bx<dyn RS>{let f=|s:Bx<dyn RS>|s; t0(f,s)}" ++ items, 0 },
        .{ "fn f<'a>(s:Bx<dyn RS+'a>)->Bx<dyn RS+'a>{let f=|s:Bx<dyn RS>|s; f(s)}" ++ items, 0 },
        .{ "fn f<'a>(s:Bx<dyn RS+'a>)->Bx<dyn RS>{let f=|s:Bx<dyn RS>|s; f(s)}" ++ items, 1 },
        .{ "fn f(){let f=|s:Bx<dyn RS>|{}; {let x=1u8; f(nw(&x));} f(nw(&2))}" ++ items, 597 },
        .{ "fn f(){let f=|s:Bx<dyn RS+'_>|{}; {let x=1u8; f(nw(&x));} f(nw(&2))}" ++ items, 0 },
    });
    try sources(false, [_]struct { void, []const u8, u16 }{
        .{ {}, "fn f(s:Bx<dyn RS>)->Bx<dyn RS>{let f=|s:Bx<dyn RS+'_>|s; f(s)}" ++ items, 1 },
    });
}

test "rust.flow a bound that names a projection whose impl it hides leaves its value to be found" {
    const items =
        " trait At:S{} trait Rh:Add{} trait Add{type Out<N:At>:Rh; fn any<N:At>(self,n:N)->Self::Out<N> where Self:S,Self::Out<N>:Rh;}";
    const in = " struct In<T>(T); impl<T:Rh> Rh for In<T>{}" ++ items;
    const ir = " struct Ir<'a,T>(&'a u8,T); impl<'a,T:Rh> Rh for Ir<'a,T>{}" ++ items;
    try sources(false, [_]struct { []const u8, u16 }{
        .{
            "impl<T:Rh> Add for In<T>{type Out<N:At>=In<T::Out<N>>; fn any<N:At>(self,n:N)->Self::Out<N> where Self::Out<N>:Rh{In(self.0.any(n))}}" ++ in,
            0,
        },
        .{
            "impl<'a,T:Rh> Add for Ir<'a,T>{type Out<N:At>=Ir<'a,T::Out<N>>; fn any<N:At>(self,n:N)->Self::Out<N> where Self::Out<N>:Rh{Ir(self.0,self.1.any(n))}}" ++ ir,
            0,
        },
        .{
            "impl<'a,T:Rh> Add for Ir<'a,T>{type Out<N:At>=Ir<'static,T::Out<N>>; fn any<N:At>(self,n:N)->Self::Out<N> where Self::Out<N>:Rh{Ir(self.0,self.1.any(n))}}" ++ ir,
            1,
        },
    });
}

test "rust.flow an object serves each lifetime of its binder" {
    const more =
        " trait G<X>{type O;fn g(&self,_:X)->Self::O;} impl<X,F:G<X>+?S> G<X> for &F{type O=F::O;fn g(&self,x:X)->F::O{(**self).g(x)}} fn go<F>(_:F) where F:for<'x> G<&'x i32,O=&'x i32>{} fn one<'a,F:G<&'a i32,O=&'a i32>>(_:&'a i32,_:F){}";
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f(h:&dyn for<'x> G<&'x i32,O=&'x i32>){go(h)}" ++ more, 0 },
        .{ "fn f<'a>(x:&'a i32,h:&dyn G<&'a i32,O=&'a i32>){one::<'a,_>(x,h)}" ++ more, 0 },
        .{ "fn f<'a>(x:&'a i32,h:&dyn G<&'static i32,O=&'static i32>){one::<'a,_>(x,h)}" ++ more, 1 },
    });
}

test "rust.flow an opaque type's bound gives its item, and nothing of how long that lasts" {
    const more =
        " trait P{type O;} trait Q:P<O=(Self::V,)>{type V;} impl<F:P<O=(X,)>,X> Q for F{type V=X;} trait M{fn m<'a,'b>(&'a self,_:&'b i32)->impl Q<V:'a>;} fn o<T:P>(_:&T)->T::O{loop{}} fn v<T:Q>(_:&T)->T::V{loop{}} fn sa<'a,T:'a>(_:&'a i32,_:T){}";
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f<'a,'b,T:M>(m:&'a T,x:&'a i32,y:&'b i32){let q=m.m(y);sa::<'a,_>(x,v(&q))}" ++ more, 1 },
        .{ "fn f<'a,'b,T:M>(m:&'a T,x:&'a i32,y:&'b i32){let q=m.m(y);sa::<'a,_>(x,o(&q).0)}" ++ more, 1 },
        .{ "fn f<'a,T:M>(m:&'a T,x:&'a i32){let q=m.m(x);sa::<'a,_>(x,v(&q));sa::<'a,_>(x,o(&q).0)}" ++ more, 0 },
        .{ "fn f<'a,'b,T:M>(m:&'a T,y:&'b i32){let q=m.m(y);sa::<'b,_>(y,v(&q))}" ++ more, 1 },
    });
}

test "rust.flow a lifetime that a closure's input leaves out once is one lifetime" {
    const more =
        " struct W<A,B>(A,B); type Sp<'a>=W<&'a i32,&'a mut &'a i32>; type On<'a>=W<&'a i32,u8>; fn w(_:&mut Sp<'_>){} fn go<F:for<'x> FnOnce(&'x i32,&'x i32)>(_:F){}";
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f(){let g=|i:&mut Sp<'_>|w(i);}" ++ more, 0 },
        .{ "fn f<'a>(_:&'a i32){let g=|i:&mut On<'_>,j:&mut On<'a>|{};}" ++ more, 0 },
    });
}

test "rust.flow the type behind an opaque one is well formed on its own" {
    const more = " enum Op<T>{N,V(T)} trait E<'a,'b>{} impl<'a,'b> E<'a,'b> for Op<&'b &'a ()>{}";
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f<'a,'b>()->impl E<'a,'b>{Op::N::<&'_ &'_ ()>}" ++ more, 1 },
        .{ "fn f<'a:'b,'b>()->impl E<'a,'b>{Op::N::<&'_ &'_ ()>}" ++ more, 0 },
    });
}

test "rust.flow a reference has an auto trait for the lifetimes that its target has it for" {
    const more = " #[lang=\"sync\"] auto trait Sy{} trait Dt{type Ph<'a>;} fn w<T:Sy>(_:&T){}";
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f<'a,T:Dt>(x:&'a T::Ph<'a>) where for<'b> T::Ph<'b>:Sy{w(&x)}" ++ more, 0 },
        .{ "fn f<'a,T:Dt>(x:&'a T::Ph<'a>) where T::Ph<'static>:Sy{w(&x)}" ++ more, 1 },
    });
}

test "rust.flow a closure whose result waits for a projection under the goal's binder" {
    const more =
        " struct Ca<'a>(&'a u8); trait Dr{type T;} struct Bx<V>(V); impl<V> Dr for Bx<V>{type T=V;} trait Yo<'a>{type O;} impl<'a> Yo<'a> for Ca<'static>{type O=Ca<'a>;} struct Yk<Y,K>(Y,K);" ++
        " fn at<Y:for<'a> Yo<'a>,K:Dr,F:for<'d> FnOnce(&'d <K as Dr>::T)-><Y as Yo<'d>>::O>(k:K,f:F)->Yk<Y,K>{loop{}} fn mk<'a>(x:&'a u8)->Ca<'a>{Ca(x)}";
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f(k:Bx<u8>)->Yk<Ca<'static>,Bx<u8>>{let r=at(k,|x|mk(x));r}" ++ more, 0 },
        .{ "fn f<'l>(k:Bx<u8>,o:&'l u8)->Yk<Ca<'static>,Bx<u8>>{let r=at(k,|x|mk(o));r}" ++ more, 1 },
    });
}

test "rust.flow an impl's parameter that only a projection's value names" {
    const more =
        " struct P2<P,Q>(P,Q); struct Bx<'a>(&'a u8); trait Into<T>{} trait Bd{type E;fn g(&self){}} trait Dc{type I;} struct G<T>(T); struct W<M:Dc>(M); impl<T:Bd> Dc for G<T>{type I=P2<T,T::E>;}" ++
        " impl<T,M> Bd for W<M> where T:Bd,T::E:Into<Bx<'static>>,M:Dc<I=P2<T,T::E>>{type E=u8;}";
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f<'a,T:Bd>(x:&'a W<G<T>>)->&'a W<G<T>> where T::E:Into<Bx<'static>>{x.g();x}" ++ more, 0 },
        .{ "fn f<'a,T:Bd>(x:&'a W<G<T>>)->&'static W<G<T>> where T::E:Into<Bx<'static>>{x.g();x}" ++ more, 1 },
    });
}

test "rust.flow a nested type costs one proof for each level" {
    const m =
        " struct L<'a>(&'a i32); struct Cn<X,Y>(X,Y); trait It{type I;} impl<'a> It for L<'a>{type I=&'a i32;} impl<X:It,Y:It<I=X::I>> It for Cn<X,Y>{type I=X::I;} fn nx<T:It>(t:T)->T::I{loop{}}";
    const deep = comptime blk: {
        var nest: []const u8 = "L(x)";
        for (0..20) |_| nest = "Cn(" ++ nest ++ ",L(y))";
        break :blk "nx(" ++ nest ++ ")}" ++ m;
    };
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f<'a>(x:&'a i32,y:&'a i32)->&'a i32 {" ++ deep, 0 },
        .{ "fn f<'a,'b>(x:&'a i32,y:&'b i32)->&'a i32 {" ++ deep, 1 },
    });
}

test "rust.flow a bound that names a constant is the one with its value" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{
            "fn f<'a,T:Dz<'a,[u8;Ln]>>(x:&'a i32)->T::O {T::d(x)} const Ln:usize=4; trait Dz<'a,A>{type O; fn d(x:&'a i32)->Self::O;}",
            0,
        },
        .{
            "fn f<'a,T:Dz<'a,[u8;Ln]>>(x:&i32)->T::O {T::d(x)} const Ln:usize=4; trait Dz<'a,A>{type O; fn d(x:&'a i32)->Self::O;}",
            1,
        },
    });
}

test "rust.flow a type that names no lifetime sends as its fields say" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{
            "fn f(b:B)->X<U> {X::<U>::n(b)} auto trait Snd{} struct B; struct U(&'static dyn Q); trait Q:Snd{} struct X<E:Snd+'static>(*const E); impl<E:Snd+'static> X<E>{fn n(b:B)->X<U>{loop{}}}",
            0,
        },
    });
}

test "rust.flow a binding around others takes the whole after they have their parts" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f(p:P)->(P,i32) {match p {x @ P(_,n)=>(x,n)}} struct P(V,i32); struct V;", 0 },
        .{ "fn f(p:P)->P {match p {x @ P(_,n) if n==1=>x, P(s,n)=>P(s,n)}} struct P(V,i32); struct V;", 0 },
        .{ "fn f(p:P)->i32 {let ref x @ P(ref y,n)=p; g(y); x.1+n} struct P(V,i32); struct V; fn g(s:&V){}", 0 },
        .{ "fn f(mut p:P)->i32 {let ref mut x @ P(_,n)=p; x.1=2; n} struct P(V,i32); struct V;", 0 },
        .{ "fn f(p:P) {let x @ P(y,_)=p;} struct P(V,i32); struct V;", 382 },
        .{ "fn f(p:P) {let x @ P(ref y,_)=p;} struct P(V,i32); struct V;", 382 },
        .{ "fn f(p:P) {let ref x @ P(y,_)=p;} struct P(V,i32); struct V;", 505 },
        .{ "fn f(mut p:P) {let ref x @ P(ref mut y,_)=p;} struct P(V,i32); struct V;", 502 },
        .{ "fn f(mut p:P) {let ref mut x @ P(ref mut y,_)=p;} struct P(V,i32); struct V;", 499 },
        .{ "fn f(mut p:P) {let ref mut x @ P(ref y,_)=p;} struct P(V,i32); struct V;", 502 },
        .{ "fn f(mut p:P) {let ref mut x @ P(y,_)=p;} struct P(V,i32); struct V;", 505 },
    });
}

test "rust.flow a record literal and pattern can number the fields of a tuple struct" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f(s:V)->P {P{1:2,0:s}} struct P(V,i32); struct V;", 0 },
        .{ "fn f(s:V)->(P,V) {(P{1:2,0:s},s)} struct P(V,i32); struct V;", 382 },
        .{ "fn f(p:P)->V {match p {P{1:2,0:s}=>s,P{0:s,..}=>s}} struct P(V,i32); struct V;", 0 },
        .{ "fn f(p:P)->V {let P{0:s,1:_}=p; s} struct P(V,i32); struct V;", 0 },
    });
}

test "rust.flow a guard in a closure relies on a pointer that the closure did not capture" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f(o:&[i32],l:i32)->i32 {let g=|i:usize|match o[i] {0=>1,c if c<l=>2,_=>3}; 1}", 0 },
        .{ "fn f(o:&mut [i32],l:i32)->i32 {let g=|i:usize|match o[i] {0=>1,c if c<l=>2,_=>3}; 1}", 0 },
        .{ "fn f(mut o:[i32;2],l:i32)->i32 {let g=|i:usize|match o[1] {0=>1,_ if {o[1]=2; true}=>2,_=>3}; 1}", 510 },
        .{ "fn f(o:&mut [i32;2],l:i32)->i32 {let g=|i:usize|match o[1] {0=>1,_ if {o[1]=2; true}=>2,_=>3}; 1}", 510 },
        // Through more than one pointer, of which the closure captured only what the last one points at.
        .{
            "fn f(o:&&V,l:i32)->i32 {let g=||match o.a {Cmd::Go{to} if to<l=>2,_=>3}; g()} struct V{a:Cmd,b:Cmd} enum Cmd{Go{to:i32},Stop}",
            0,
        },
        .{
            "fn f(o:&&&V,l:i32)->i32 {let g=||match o.a {Cmd::Go{to} if to<l=>2,_=>3}; g()} struct V{a:Cmd,b:Cmd} enum Cmd{Go{to:i32},Stop}",
            0,
        },
        .{
            "fn f(o:&mut &mut V,l:i32)->i32 {let g=||match o.a {Cmd::Go{to} if to<l=>2,_=>3}; g()} struct V{a:Cmd,b:Cmd} enum Cmd{Go{to:i32},Stop}",
            0,
        },
        .{
            "fn f(o:&(&V,u8),l:i32)->i32 {let g=||match o.0.a {Cmd::Go{to} if to<l=>2,_=>3}; g()} struct V{a:Cmd,b:Cmd} enum Cmd{Go{to:i32},Stop}",
            0,
        },
        .{
            "fn f(o:&mut &mut V,l:i32)->i32 {let mut g=||match o.a {Cmd::Go{to} if {o.a=Cmd::Stop; true}=>2,_=>3}; g()} struct V{a:Cmd,b:Cmd} enum Cmd{Go{to:i32},Stop}",
            506,
        },
        .{
            "fn f<'a>(o:&mut &'a V,n:&'a V)->i32 {let mut g=||match o.a {Cmd::Go{to} if {*o=n; true}=>2,_=>3}; g()} struct V{a:Cmd,b:Cmd} enum Cmd{Go{to:i32},Stop}",
            510,
        },
    });
}

test "rust.flow a closure captures what the call behind `*` or an index is on, also when `_` drops the result" {
    const items =
        " #[lang=\"index\"] trait Ix{type Output; fn index(&self,i:usize)->&Self::Output;} struct P<T>(T); impl<T> Deref for P<T>{type Target=T; fn deref(&self)->&T{&self.0}} impl<T> Ix for P<T>{type Output=T; fn index(&self,i:usize)->&T{&self.0}} fn eat<T>(_:T){}";
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f(n:P<u32>) {let g=move ||{let _=*n;}; g()}" ++ items, 0 },
        .{ "fn f(n:&P<(u32,u32)>) {let g=||{let _=n.0;}; g()}" ++ items, 0 },
        .{ "fn f(n:P<u32>) {let g=||match *n {_=>{}}; g()}" ++ items, 0 },
        .{ "fn f(n:P<u32>) {let g=||{let _=*n;}; eat(n); g()}" ++ items, 505 },
        .{ "fn f(n:P<u32>) {let g=move ||{let _=*n;}; eat(n); g()}" ++ items, 382 },
        .{ "fn f(n:&[i32]) {let g=||{let _=n[0];}; g()}" ++ items, 0 },
        .{ "fn f(mut n:[i32;2]) {let g=||{let _=n[1];}; n[0]=1; g()}" ++ items, 506 },
        // The language's own `*` reads nothing.
        .{ "fn f(n:&u32) {let g=||{let _=*n;}; g()}" ++ items, 0 },
    });
}

test "rust.flow a projection lasts as long as its arguments, whatever else was promised of it" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{
            "fn f<'f,F:T<'f>>(x:&'f F,d:R<'_,F::Id>) {d.r(x)} trait T<'a>{type Id;} struct R<'d,I>(&'d I); impl<'d,I> R<'d,I>{fn r<'f,G:T<'f,Id=I>>(&self,f:&'f G) where I:'f {}}",
            0,
        },
        .{
            "fn f<'f,'g,F:T<'f>>(x:&'f F,g:P<'g>,d:R<'_,F::Id>) {d.r(g)} trait T<'a>{type Id;} struct R<'d,I>(&'d I); impl<'d,I> R<'d,I>{fn r<'f>(&self,f:P<'f>) where I:'f {}} struct P<'x>(*mut &'x i32);",
            1,
        },
        .{
            "fn f<'f,'g:'f,F:T<'f>>(x:&'g F,g:P<'f>,d:R<'_,F::Id>) {d.r(g)} trait T<'a>{type Id;} struct R<'d,I>(&'d I); impl<'d,I> R<'d,I>{fn r<'f>(&self,f:P<'f>) where I:'f {}} struct P<'x>(*mut &'x i32);",
            0,
        },
        .{
            "fn f<'a,T>(b:&'a [u8;Z::N],t:T)->Q<T,&'a [u8;Z::N]> {Q(t,b)} struct Q<T,U>(T,U); struct Z; impl Z{const N:usize=1;}",
            0,
        },
    });
}

test "rust.flow a closure unsized to a higher-ranked object proves its output projection" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{
            "fn f<'v>(st:&mut Store<'v>,k:u8){let a=|_| Answer(k); let b=|_:&Store<'v>,i| (||a(i))(); take(st,&b);} struct Answer(u8); struct Store<'v>(&'v u8); fn take<'v>(_:&mut Store<'v>,_:&dyn Fn(&Store<'v>,u8)->Answer){}",
            0,
        },
    });
}

test "rust.flow a lifetime that a signature inside an object needs is known" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f<'a,I>(p:P<'a,I>) {n::<'a,I>()} struct P<'a,I> {m:&'a dyn Fn(&'a [I])->i32} fn n<'a:'a,T:'a>(){}", 0 },
        .{ "fn f<'a,I>(p:&dyn Fn(&'a I)) {n::<'a,I>()} fn n<'a:'a,T:'a>(){}", 0 },
        .{ "fn f<'a,I>(p:&dyn Fn(i32)->&'a I) {n::<'a,I>()} fn n<'a:'a,T:'a>(){}", 0 },
        .{ "fn f<'a,I>(p:fn(&'a I)) {n::<'a,I>()} fn n<'a:'a,T:'a>(){}", 0 },
        .{ "fn f<'a,I>(p:for<'x> fn(&'x &'a I)) {n::<'a,I>()} fn n<'a:'a,T:'a>(){}", 0 },
        .{ "fn f<'a,I>(p:fn(&I),y:&'a i32) {n::<'a,I>()} fn n<'a:'a,T:'a>(){}", 1 },
        .{ "fn f<'a,I>(p:&dyn Fn(I),y:&'a i32) {n::<'a,I>()} fn n<'a:'a,T:'a>(){}", 1 },
    });
}

test "rust.flow a closure captures what a reference points at where another reference is asked for" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f<'a>(x:&'a u8)->impl Fn()+'a {k(||{v(x);})} fn k<F:Fn()>(f:F)->F{f} fn v(x:&u8){}", 0 },
        .{ "fn f<'a>(x:&'a u8)->impl Fn()+'a {k(||{let y:&u8=if true {x} else {&1};})} fn k<F:Fn()>(f:F)->F{f}", 0 },
        .{ "fn f<'a>(x:&'a u8)->impl Fn()+'a {k(||{let y:(&u8,u8)=(x,1);})} fn k<F:Fn()>(f:F)->F{f}", 0 },
        .{ "fn f<'a>(x:&'a u8)->impl Fn()+'a {k(||{let mut y=&3; y=x;})} fn k<F:Fn()>(f:F)->F{f}", 0 },
        .{ "fn f<'a>(x:&'a u8)->impl Fn()+'a {k(||{v(x);})} fn k<F:Fn()>(f:F)->F{f} fn v<T>(x:T){}", 373 },
        .{ "fn f<'a>(x:&'a u8)->impl Fn()+'a {k(||{let y=x;})} fn k<F:Fn()>(f:F)->F{f}", 373 },
        .{ "fn f<'a>(x:u8)->impl Fn()+'a {k(||{v(&x);})} fn k<F:Fn()>(f:F)->F{f} fn v(x:&u8){}", 373 },
    });
}

test "rust.flow bounds whose arguments are one through a projection give one value" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{
            "fn f<'a,T:I<O=u8>+M<<T as I>::O,R=&'a u8>+M<<U as I>::O,R=&'a u8>,U:I<O=u8>>(x:<T as M<u8>>::R)->&'a u8{x} trait I{type O;} trait M<X>{type R;}",
            0,
        },
        .{
            "fn f<'a,'b,T:I<O=u8>+M<<T as I>::O,R=&'a u8>+M<<U as I>::O,R=&'a u8>,U:I<O=u8>>(x:<T as M<u8>>::R,y:&'b u8)->&'b u8{x} trait I{type O;} trait M<X>{type R;}",
            1,
        },
    });
}

test "rust.flow a goal without lifetimes pays what the impl that proves it asks" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{
            "fn f(x:W)->V{g(x)} struct W; struct V; struct K<'a>(&'a u8); trait I<T>{} trait M<T>{} impl M<K<'static>> for W{} impl<X:M<K<'static>>> I<X> for V{} fn g<T,R:I<T>>(x:T)->R{loop{}}",
            0,
        },
        .{
            "fn f(x:W){g(x)} struct W; trait O<R>{} impl<'r> O<&'r W> for W{} trait N{} impl<T> N for T where T:for<'r> O<&'r T>{} fn g<T:N>(x:T){}",
            0,
        },
        .{
            "fn f(x:W){h(x)} struct W; trait O<R>{} impl<'r> O<&'r W> for W{} trait N{} impl<T> N for T where T:for<'r> O<&'r T>{} trait P{} impl<T:N> P for T{} fn h<T:P>(x:T){}",
            0,
        },
    });
}

test "rust.flow a projection that method lookup leaves as it is owes nothing" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{
            "fn f<'a,W:P<'a>>(x:W::R)->u8 where W::R:I<u8>{x.conv()} trait P<'a>{type R:'a+Deref;} trait I<T>:S{fn into(self)->T;} trait Cv:S{fn conv<T>(self)->T where Self:I<T>;} impl<X> Cv for X{fn conv<T>(self)->T where Self:I<T>{self.into()}}",
            0,
        },
        .{
            "fn f<'a,'b,W:P<'a>+P<'b>>(x:<W as P<'a>>::R)->&'b u8 where <W as P<'a>>::R:I<&'a u8>{x.conv()} trait P<'a>{type R:'a+Deref;} trait I<T>:S{fn into(self)->T;} trait Cv:S{fn conv<T>(self)->T where Self:I<T>;} impl<X> Cv for X{fn conv<T>(self)->T where Self:I<T>{self.into()}}",
            1,
        },
    });
}

test "rust.flow a deref step before inference knows its type owes nothing unless it is taken" {
    const items =
        " struct V<T>(*const T); impl<T> V<T>{fn len(&self)->u8{0} fn get(&self)->T{loop{}}} struct L<T>(V<T>); struct W<T>(T); impl<T:Deref> Deref for W<T>{type Target=T::Target; fn deref(&self)->&T::Target{self.0.deref()}} impl<T> W<L<T>>{fn new()->W<L<T>>{loop{}} fn put(&mut self,_x:T){}}";
    const any = items ++ " impl<T> Deref for L<T>{type Target=V<T>; fn deref(&self)->&V<T>{&self.0}}";
    const static = items ++ " impl<T:'static> Deref for L<T>{type Target=V<T>; fn deref(&self)->&V<T>{&self.0}}";
    const passed = "fn f(){let v=1u8; let mut w=W::<L<_>>::new(); w.put(&v);}";
    const taken = "fn f()->u8{let v=1u8; let mut w=W::<L<_>>::new(); let n=w.len(); w.put(&v); n}";
    try sources(false, [_]struct { []const u8, u16 }{
        .{ passed ++ any, 0 },
        .{ passed ++ static, 0 },
        .{ taken ++ any, 0 },
        .{ taken ++ static, 597 },
        .{
            "fn f()->u8{let v=1u8; let mut w=W::<L<_>>::new(); w.put(&v); let u=2u8; w.put(&u); w.len()}" ++ static,
            597,
        },
        .{ "fn f()->&'static u8{let v=1u8; let mut w=W::<L<_>>::new(); let r=w.get(); w.put(&v); r}" ++ any, 515 },
    });
}

test "rust.flow an object at the end of a struct behind a pointer coerces to a shorter bound" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f<'a,'b>(x:&'a mut W<dyn T+'b>)->&'a mut W<dyn T+'a>{x} trait T{} struct W<X:?S>(u8,X);", 0 },
        .{
            "fn f<'a,'b>(x:&'a mut V<W<dyn T+'b>>)->&'a mut V<W<dyn T+'a>>{x} trait T{} struct W<X:?S>(u8,X); struct V<X:?S>(u8,X);",
            0,
        },
        .{ "fn f<'a>(x:&'a mut W<dyn T+'a>)->&'a mut W<dyn T+'static>{x} trait T{} struct W<X:?S>(u8,X);", 1 },
        .{ "fn f<'a,'b>(x:&'a mut W<dyn T+'b>)->&'a mut W<dyn T+'a>{x} trait T{} struct W<X:?S>(*mut X,X);", 1 },
        .{ "fn f<'a,'b>(x:&'a mut W<dyn T+'b>)->&'a mut W<dyn T+'a>{x} trait T{} struct W<X:?S>(u8,*const X);", 1 },
    });
}

// The audit of drops walks the unwinding path.
test "rust.flow a binding ends when a temporary of its let panics in its destructor" {
    const items =
        " enum O<T>{Y(T),N} struct G(i32); impl D for G{fn release(&mut self){}} fn g()->G{G(1)} fn w(_:&G)->G{G(2)} fn o(_:&G)->O<G>{O::N}";
    inline for (.{
        "fn f(){let x=w(&w(&g()));}",
        "fn f(){let a=g(); let (x,y)=(w(&g()),w(&a));}",
        "fn f(){let O::Y(x)=o(&g()) else {return};}",
    }) |body| try sources(false, [_]struct { []const u8, u16 }{.{ body ++ items, 0 }});
}

test "rust.flow the temporaries of a let with an else end with it" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{
            "fn f(x:&mut(u8,u8))->u8{let O::Y(a)=h(&G(&mut x.0)) else {return 1}; let y=&mut *x; y.1} enum O<T>{Y(T),N} struct G<'a>(&'a mut u8); impl D for G<'_>{fn release(&mut self){}} fn h(_:&G)->O<u8>{O::N}",
            0,
        },
        .{
            "fn f(x:&mut(u8,u8))->u8{let O::Y(a)=h(&G(&mut x.0)) else {let y=&mut *x; return y.1}; 1} enum O<T>{Y(T),N} struct G<'a>(&'a mut u8); impl D for G<'_>{fn release(&mut self){}} fn h(_:&G)->O<u8>{O::N}",
            0,
        },
        .{
            "fn f(x:&mut(u8,u8))->u8{let O::Y(a)=h(&G(&mut x.0)) else {return 1}; *a} enum O<T>{Y(T),N} struct G<'a>(&'a mut u8); impl D for G<'_>{fn release(&mut self){}} fn h<'a>(_:&'a G)->O<&'a u8>{O::N}",
            716,
        },
        .{
            "fn f(x:u8)->u8{let O::Y(a)=&O::Y(G(x)) else {return 1}; a.0} enum O<T>{Y(T),N} struct G(u8); impl D for G{fn release(&mut self){}}",
            0,
        },
    });
}

test "rust.flow the end of a struct looks at no more of an opaque field than its bound says" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{
            "fn f(){let w; let x=1u8; w=W{p:m(&x)};} trait T{} impl T for u8{} type P<'a>=impl T+'static; #[define_opaque(P)] fn m<'a>(x:&'a u8)->P<'a>{1u8} struct W<'a>{p:P<'a>}",
            0,
        },
        .{
            "fn f(){let w; let x=1u8; w=W{p:m(&x)};} trait T{} impl T for u8{} type P<'a>=impl T; #[define_opaque(P)] fn m<'a>(x:&'a u8)->P<'a>{1u8} struct W<'a>{p:P<'a>}",
            597,
        },
        .{
            "fn f(){let w; let x=1u8; w=W{p:m(&x)};} trait T{} impl T for u8{} type P<'a>=impl T+'a; #[define_opaque(P)] fn m<'a>(x:&'a u8)->P<'a>{1u8} struct W<'a>{p:P<'a>}",
            597,
        },
    });
}

test "rust.flow an object lives as long as its traits ask" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f(a:&(dyn P+'_))->u8{g(a)} fn g(a:&dyn P)->u8{0} trait P:'static{}", 0 },
        .{ "fn f(a:&(dyn P+'_))->u8{a.k()} trait P:'static{fn k(&self)->u8;}", 0 },
        .{ "fn f<'b,'x>(a:&'b mut (dyn P+'x))->&'b mut (dyn P+'static){a} trait P:'static{}", 0 },
        .{ "fn f<'b,'x>(a:&'b mut (dyn G+'x))->&'b mut (dyn G+'static){a} trait P:'static{} trait G:P{}", 0 },
        .{ "fn f<'c,'x,'b>(a:&'c mut (dyn P<'b>+'x))->&'c mut (dyn P<'b>+'b){a} trait P<'b>:'b{}", 0 },
        .{ "fn f<'b,'x>(a:&'b mut (dyn P+'x))->&'b mut (dyn P+'static){a} trait P{}", 1 },
    });
}

test "rust.flow a static that cannot change is not borrowed to change it" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f(){let _=&mut A;}static A:u8=0;", 596 },
        .{ "fn f(){let _=&raw mut A;}static A:u8=0;", 596 },
        .{ "fn f(){let _=&raw mut A as *const u8;}static A:u8=0;", 596 },
        .{ "fn f(){let _=&mut A.0;}static A:(u8,)=(0,);", 596 },
        .{ "fn f(){let r=&raw mut A;}static mut A:u8=0;", 0 },
        .{ "fn f(){let _=&raw const A as *const u8;}static A:u8=0;", 0 },
        .{ "fn f()->&'static u8{&A}static A:u8=0;", 0 },
    });
}

test "rust.flow the fields of two variants are never one place" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{
            "fn f(s:&mut E,c:u8){match s{E::A(r,_) if *r==c=>{*s=E::A(1,O::N);} E::B(O::S(_))=>{} _=>{}}} enum O{N,S(u8)} enum E{A(u8,O),B(O)}",
            0,
        },
        .{ "fn f(s:&mut E,c:u8){match s{E::A(r) if *r==c=>{*r=2;} E::B(3)=>{} _=>{}}} enum E{A(u8),B(u8)}", 0 },
        .{ "fn f(s:&mut E){match s{E::A(3) if {*s=E::B(1); true}=>{} _=>{}}} enum E{A(u8),B(u8)}", 510 },
        .{
            "fn f(s:&mut E){if let E::B(a)=s{let x=&mut *a; if let E::B(b)=s{let y=&mut *b; *x=1; *y=1;}}} enum E{A(u8),B(u8)}",
            503,
        },
        .{ "fn f(s:&mut E){if let E::B(a)=s{*s=E::A(1); *a=1;}} enum E{A(u8),B(u8)}", 506 },
    });
}

test "rust.flow a closure captures only the fields that an update takes" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f(s:W){let q=s.a; let g=|a| W{a,..s}; g(q);} struct V; struct W{a:V,b:V,c:u8}", 0 },
        .{ "fn f(s:W){let g=move |a| W{a,..s}; g(s.a);} struct V; struct W{a:V,b:V,c:u8}", 0 },
        .{ "fn f(s:&mut W){let r=&mut s.a; let g=||W{a:1,..*s}; g(); *r=1;} struct W{a:u8,b:u8}", 0 },
        .{ "fn f(s:W){let g=|a| W{a,..s}; g(V); s.b;} struct V; struct W{a:V,b:V,c:u8}", 382 },
        .{ "fn f(s:W){let g=|a| W{a,..s}; g(V); g(V);} struct V; struct W{a:V,b:V,c:u8}", 382 },
        .{ "fn f(mut s:W){let g=|| W{a:1,..s}; s.b=2; g();} struct W{a:u8,b:u8}", 506 },
        .{ "fn f(mut s:W){let g=|| W{a:1,..s}; s.a=2; g();} struct W{a:u8,b:u8}", 0 },
    });
}

test "rust.flow a type beside a let holds for any pattern and any value" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f(){let _:u8=g(); let _:&'static u8=&1; let _:[();0]=[(); 1-1];} fn g()->u8{1}", 0 },
        .{ "fn f<'a>(x:&'a u8){let _:&'a u8=g(x);} fn g<'b>(x:&'b u8)->&'b u8{x}", 0 },
        .{ "fn f(){let x=1u8; let _:&'static u8=g(&x);} fn g<'b>(x:&'b u8)->&'b u8{x}", 597 },
        .{ "fn f<'a>(x:&'a u8){let _:O<&'static u8>=O::S(x);} enum O<T>{N,S(T)}", 1 },
        .{ "fn f<'a>(x:&'a u8){let O::S(_):O<&'static u8>=O::S(x) else{return}; } enum O<T>{N,S(T)}", 1 },
        .{
            "fn f<'a>(x:&'a u8){let O::S(y):O<&'a u8>=g(x) else{return}; let z:&'a u8=y;} enum O<T>{N,S(T)} fn g<T>(x:T)->O<T>{O::S(x)}",
            0,
        },
        .{ "fn f()->u8{let (a,b):(&'static u8,u8)=C; *a+b} const C:(&'static u8,u8)=(&1,2);", 0 },
        .{ "fn f(){let _:V=V; let _:V=g();} struct V; impl D for V{fn release(&mut self){}} fn g()->V{V}", 0 },
        .{ "fn f<'a>(x:&'a u8){let O::<&'static u8>::S(_)=O::S(x) else{return}; } enum O<T>{N,S(T)}", 1 },
    });
}

test "rust.flow a call of Deref or Index borrows a constant that lives forever" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{
            "fn f()->&'static [u8]{&*V} struct W<T>(T); impl<T> Deref for W<T>{type Target=[T]; fn deref(&self)->&[T]{loop{}}} const V:W<u8>=W(1);",
            0,
        },
        .{
            "fn f()->&'static [u8]{V.g()} impl T for [u8]{} trait T{fn g(&self)->&Self{self}} struct W<T>(T); impl<T> Deref for W<T>{type Target=[T]; fn deref(&self)->&[T]{loop{}}} const V:W<u8>=W(1);",
            0,
        },
        .{
            "fn f()->&'static [u8]{&*V} struct W<T>(T); impl<T> D for W<T>{fn release(&mut self){}} impl<T> Deref for W<T>{type Target=[T]; fn deref(&self)->&[T]{loop{}}} const V:W<u8>=W(1);",
            515,
        },
    });
}

test "rust.flow a guard sees each binding through a shared reference, and only then is the value kept from change" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f(x:&mut u64,o:u8){match *x{0=>{} ref mut s if o==1=>{*s=1;} _=>{}}}", 0 },
        .{ "fn f(x:&mut E,o:u8){match x{E::A(0)=>{} E::A(s) if *s>o as u64=>{*s=1;} _=>{}}} enum E{A(u64),B}", 0 },
        .{ "fn f(x:&mut E){match *x{E::A(ref mut s) if {*s=2; false}=>{} _=>{}}} enum E{A(u64),B}", 594 },
        .{
            "fn f(x:&mut E){match *x{E::A(0)=>{} E::A(ref mut s) if {let q=&mut *s; false}=>{} _=>{}}} enum E{A(u64),B}",
            596,
        },
        .{ "fn f(x:u8){match x{mut y if {y=2; false}=>{} _=>{}}}", 594 },
        .{ "fn f(x:u8)->u8{match x{mut y if y>2=>{y+=1; y} _=>0}} fn l(b:&str)->u8{0}", 0 },
        .{ "fn f(x:&mut u64){match *x{0=>{} s if {*x=1; false}=>{} _=>{}}}", 506 },
        .{ "fn f(x:&mut u64){match *x{0=>{} _ if {*x=1; false}=>{} _=>{}}}", 510 },
        .{ "fn f(x:(u8,&str))->u8{match x{(a@1..=5,b) if l(b)>a=>a,_=>0}} fn l(b:&str)->u8{0}", 0 },
    });
}

test "rust.flow an array of one element takes its value" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f()->[Own;1]{[Own(1);1]} struct Own(i32);", 0 },
        .{ "fn f(){let v:[Own;1]=[g();1]; let w:[Own;0]=[g();0];} struct Own(i32); fn g()->Own{Own(1)}", 0 },
        .{ "fn f(o:Own){let v=[o;1]; let w=o;} struct Own(i32);", 382 },
        .{ "fn f(o:Own){let v:[Own;0]=[o;0]; let w=o;} struct Own(i32);", 382 },
    });
}

test "rust.flow what a match leaves when it takes a value that has a destructor ends in the order of its making" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{
            "fn f()->i32{match q(&g()){O::A(x)=>x,O::B=>return 2}.go()} struct G(i32); fn g()->G{G(1)} struct W<'a>(&'a i32); impl<'a> D for W<'a>{fn release(&mut self){}} impl<'a> W<'a>{fn go(self)->i32{1}} enum O<T>{A(T),B} fn q(x:&G)->O<W<'_>>{O::B}",
            0,
        },
        .{
            "fn f()->i32{match q(&g()){O::A(x)=>x,O::B=>return 2}; 1} struct G(i32); fn g()->G{G(1)} impl D for G{fn release(&mut self){}} struct W<'a>(&'a i32); impl<'a> D for W<'a>{fn release(&mut self){}} enum O<T>{A(T),B} fn q(x:&G)->O<W<'_>>{O::B}",
            0,
        },
        .{
            "fn f()->i32{match (q(&g()),g()){(O::A(x),y)=>x,_=>return 2}; 1} struct G(i32); fn g()->G{G(1)} impl D for G{fn release(&mut self){}} struct W<'a>(&'a i32); impl<'a> D for W<'a>{fn release(&mut self){}} enum O<T>{A(T),B} fn q(x:&G)->O<W<'_>>{O::B}",
            0,
        },
        .{
            "fn f(c:bool)->i32{match c{true=>w(&g()),false=>return 2}.go()} struct G(i32); fn g()->G{G(1)} struct W<'a>(&'a i32); impl<'a> D for W<'a>{fn release(&mut self){}} impl<'a> W<'a>{fn go(self)->i32{1}} fn w(x:&G)->W<'_>{W(&x.0)}",
            716,
        },
    });
}

test "rust.flow an operand that waits ends before the temporaries of its statement" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{
            "fn f(){let m=1; c(b(&m),see(&g()));} struct B<'a>(*mut &'a i32); impl<'a> D for B<'a>{fn release(&mut self){}} struct G(i32); impl D for G{fn release(&mut self){}} fn g()->G{G(1)} fn b<'a>(x:&'a i32)->B<'a>{loop{}} fn see(x:&G)->&i32{&x.0} fn c<'a>(x:B<'a>,y:&'a i32)->i32{1}",
            0,
        },
        .{
            "fn f(){let m=1; let r=c(b(&m),match o(&g()){O::A(x)=>x,O::B=>return}); r;} struct B<'a>(*mut &'a i32); impl<'a> D for B<'a>{fn release(&mut self){}} struct G(i32); impl D for G{fn release(&mut self){}} fn g()->G{G(1)} fn b<'a>(x:&'a i32)->B<'a>{loop{}} enum O<T>{A(T),B} fn o(x:&G)->O<&i32>{O::A(&x.0)} fn c<'a>(x:B<'a>,y:&'a i32)->i32{1}",
            0,
        },
        .{
            "fn f(m:&i32)->i32{c(b(m),see(&g()))} struct B<'a>(*mut &'a i32); impl<'a> D for B<'a>{fn release(&mut self){}} struct G(i32); impl D for G{fn release(&mut self){}} fn g()->G{G(1)} fn b<'a>(x:&'a i32)->B<'a>{loop{}} fn see(x:&G)->&i32{&x.0} fn c<'a>(x:B<'a>,y:&'a i32)->i32{1}",
            716,
        },
    });
}

test "rust.flow a pattern goes through a field whose type a projection or a constant names, and a deref calls a variant" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{
            "fn f(x:&Ex<L>)->u8{match x{Ex::Out(Od::Sp(a,b))=>*a,Ex::Out(Od::Co(c))=>*c,Ex::E=>1}} trait P{type O;} struct L; enum Od{Sp(u8,u8),Co(u8)} impl P for L{type O=Od;} enum Ex<X:P>{Out(X::O),E}",
            0,
        },
        .{
            "fn f(k:&mut Q)->u8{match k{Q::Fe(O::A(x))=>{**x=[1;N];1},Q::Fe(O::B)=>2,Q::Ch(k)=>**k}} const N:usize=4; enum O<T>{A(T),B} enum Q<'a>{Ch(&'a u8),Fe(O<&'a mut [u8;N]>)}",
            0,
        },
        .{
            "fn f(k:&mut Q)->u8{match k{Q::Fe(O::A(x))=>{let y=&**x; **x=[1;N]; y;1},_=>2}} const N:usize=4; enum O<T>{A(T),B} enum Q<'a>{Ch(&'a u8),Fe(O<&'a mut [u8;N]>)}",
            506,
        },
        .{
            "fn f()->u8{W::G()} enum W{G} fn five()->u8{5} static F:fn()->u8=five; impl Deref for W{type Target=fn()->u8; fn deref(&self)->&fn()->u8{&F}}",
            0,
        },
    });
}

test "rust.flow the size of a value rests on a projection whose impl asks for a lifetime" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{
            "fn f<'a>(n:&'a Name)->Sh<'a,Name>{let s=Pg::none(&n.inner); Sh(s.0)} trait Pg<'a>{type O; fn none(&'a self)->Sh<'a,Self>;} struct Sh<'a,T:?S+Pg<'a>>(<T as Pg<'a>>::O); trait Mm{type Ta;} struct Sd<T,M:Mm<Ta=T>>(T,M); impl<'a,T:'static,M:Mm<Ta=T>+'static> Pg<'a> for Sd<T,M>{type O=&'a Self; fn none(&'a self)->Sh<'a,Self>{Sh(self)}} struct Fi; struct Km; impl Mm for Km{type Ta=Fi;} struct Name{inner:Sd<Fi,Km>} impl<'a> Pg<'a> for Name{type O=&'a Sd<Fi,Km>; fn none(&'a self)->Sh<'a,Self>{Sh(&self.inner)}}",
            0,
        },
        .{
            "fn f<'a,T:'static>(n:&'a Sd<T>){let s=n.none();} trait Pg<'a>{type O; fn none(&'a self)->Sh<'a,Self>;} struct Sh<'a,T:?S+Pg<'a>>(<T as Pg<'a>>::O); struct Sd<T>(T); impl<'a,T:'static> Pg<'a> for Sd<T>{type O=&'a Self; fn none(&'a self)->Sh<'a,Self>{Sh(self)}}",
            0,
        },
        .{
            "fn f<'a,'b>(n:&'a Sd<&'b u8>){let s=n.none();} trait Pg<'a>{type O; fn none(&'a self)->Sh<'a,Self>;} struct Sh<'a,T:?S+Pg<'a>>(<T as Pg<'a>>::O); struct Sd<T>(T); impl<'a,T:'static> Pg<'a> for Sd<T>{type O=&'a Self; fn none(&'a self)->Sh<'a,Self>{Sh(self)}}",
            1,
        },
        .{
            "fn f<'a,'b>(n:&'a Sd<&'b u8>){let s:Op<Sh<'a,Sd<&'b u8>>>=Op::N;} trait Pg<'a>{type O;} struct Sh<'a,T:?S+Pg<'a>>(<T as Pg<'a>>::O); struct Sd<T>(T); impl<'a,T:'static> Pg<'a> for Sd<T>{type O=&'a Self;} enum Op<T>{N,V(T)}",
            1,
        },
        .{
            "fn f<'a>(n:&'a Sd<&'static u8>){let s=n.none();} trait Pg<'a>{type O; fn none(&'a self)->Sh<'a,Self>;} struct Sh<'a,T:?S+Pg<'a>>(<T as Pg<'a>>::O); struct Sd<T>(T); impl<'a,T:'static> Pg<'a> for Sd<T>{type O=&'a Self; fn none(&'a self)->Sh<'a,Self>{Sh(self)}}",
            0,
        },
    });
}

test "rust.flow a branch on a constant owes what the constant asks for" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{
            "fn f<'v,V:Vl<'v>>(x:&'v V)->u8 where G<V>:L<'v>{if <G<V>>::F{1}else{2}} trait L<'v>{const F:bool;} struct G<V>(V); trait Vl<'v>{}",
            0,
        },
        .{
            "fn f<'v,'a>(x:&'a u8,y:&'v u8)->u8{if <G<&'a u8> as L<'v>>::F{1}else{2}} trait L<'v>{const F:bool;} struct G<V>(V); impl<'v> L<'v> for G<&'v u8>{const F:bool=true;}",
            1,
        },
    });
}

test "rust.flow nested combinators cost one proof each" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{
            "fn f<'a>(z:&'a u8)->&'a u8{go(mp(mp(mp(mp(mp(mp(mp(mp(mp(mp(mp(mp(St(z),|x:&'a u8|{let y=z; x}),|x:&'a u8|{let y=z; x}),|x:&'a u8|{let y=z; x}),|x:&'a u8|{let y=z; x}),|x:&'a u8|{let y=z; x}),|x:&'a u8|{let y=z; x}),|x:&'a u8|{let y=z; x}),|x:&'a u8|{let y=z; x}),|x:&'a u8|{let y=z; x}),|x:&'a u8|{let y=z; x}),|x:&'a u8|{let y=z; x}),|x:&'a u8|{let y=z; x}))} trait Fu{type O;} struct St<T>(T); impl<T> Fu for St<T>{type O=T;} trait Ca<A>{type R;} impl<A,F,Q> Ca<A> for F where F:FnOnce(A)->Q{type R=Q;} struct Mp<A,F>(A,F); impl<A:Fu,F,Q> Fu for Mp<A,F> where F:Ca<A::O,R=Q>{type O=Q;} fn mp<A:Fu,F>(a:A,f:F)->Mp<A,F> where F:Ca<A::O>{Mp(a,f)} fn go<A:Fu>(a:A)->A::O{loop{}}",
            0,
        },
        .{
            "fn f<'a,'b>(z:&'a u8)->&'b u8{go(mp(mp(mp(mp(mp(mp(mp(mp(mp(mp(mp(mp(St(z),|x:&'a u8|{let y=z; x}),|x:&'a u8|{let y=z; x}),|x:&'a u8|{let y=z; x}),|x:&'a u8|{let y=z; x}),|x:&'a u8|{let y=z; x}),|x:&'a u8|{let y=z; x}),|x:&'a u8|{let y=z; x}),|x:&'a u8|{let y=z; x}),|x:&'a u8|{let y=z; x}),|x:&'a u8|{let y=z; x}),|x:&'a u8|{let y=z; x}),|x:&'a u8|{let y=z; x}))} trait Fu{type O;} struct St<T>(T); impl<T> Fu for St<T>{type O=T;} trait Ca<A>{type R;} impl<A,F,Q> Ca<A> for F where F:FnOnce(A)->Q{type R=Q;} struct Mp<A,F>(A,F); impl<A:Fu,F,Q> Fu for Mp<A,F> where F:Ca<A::O,R=Q>{type O=Q;} fn mp<A:Fu,F>(a:A,f:F)->Mp<A,F> where F:Ca<A::O>{Mp(a,f)} fn go<A:Fu>(a:A)->A::O{loop{}}",
            1,
        },
    });
}

test "rust.flow uses of one closed function pointer type share its lifetimes" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{
            "fn f(i:usize)->fn(&u8)->&u8{static T:[fn(&u8)->&u8;4]=[g,h,g,h]; T[i]} fn g(x:&u8)->&u8{x} fn h(x:&u8)->&u8{let _=x; x}",
            0,
        },
    });
}

test "rust.flow a constant in a constant of an impl has the bounds of the impl" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{
            "fn f<L:T0,R:T0>()->&'static <Ex<L::Pa,R::Pa> as P>::V{<Ex<L,R> as T0>::V} struct Ex<L,R>{l:L,r:R} trait P{type V:'static;} impl<L:P,R:P> P for Ex<L,R>{type V=Ex<&'static L::V,&'static R::V>;} trait T0{type Pa:P; const V:&'static <Self::Pa as P>::V;} impl<L:T0,R:T0> T0 for Ex<L,R>{type Pa=Ex<L::Pa,R::Pa>; const V:&'static <Self::Pa as P>::V=&const{Ex{l:L::V,r:R::V}};}",
            0,
        },
    });
}

test "rust.flow a pattern may pass over a field whose type rests on a lifetime" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{
            "fn f(v:&V)->u8{match v{V::S(_)=>1,V::B(x)=>**x}} trait To<'a,P>{type O:'a;} impl<'a> To<'a,u8> for str{type O=u32;} impl<'a,P,T:?S+To<'a,P>> To<'a,P> for &'a T{type O=T::O;} enum V<'a>{S(<&'a str as To<'a,u8>>::O),B(&'a u8)}",
            0,
        },
        .{
            "fn f<'a,'b>(v:V<'a>)->&'b u8{match v{V::S(x)=>x,V::B(x)=>&1}} trait To<'a,P>{type O:'a;} impl<'a> To<'a,u8> for str{type O=&'a u8;} impl<'a,P,T:?S+To<'a,P>> To<'a,P> for &'a T{type O=T::O;} enum V<'a>{S(<&'a str as To<'a,u8>>::O),B(&'a u8)}",
            1,
        },
    });
}

test "rust.flow a move closure takes a value with a destructor whole" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{
            "fn f(g:G)->u8 {let c=move||{let w=&g.0; w.0}; c()} struct W(u8); struct G(W,u8); impl D for G{fn release(&mut self){}}",
            0,
        },
        .{
            "fn f(g:G)->u8 {let c=move||{let w=&g.0; w.0}; c()+g.1} struct W(u8); struct G(W,u8); impl D for G{fn release(&mut self){}}",
            382,
        },
        .{
            "fn f(g:G)->u8 {let c=move||g.1; c()+g.1} struct W(u8); struct G(W,u8); impl D for G{fn release(&mut self){}}",
            0,
        },
        .{ "fn f(g:G)->u8 {let c=move||{let w=&g.0; w.0}; c()+g.1} struct W(u8); struct G(W,u8);", 0 },
        .{
            "fn f(p:(G,W))->W {let c=move||{let w=&(p.0).0; w.0}; c(); p.1} struct W(u8); struct G(W,u8); impl D for G{fn release(&mut self){}}",
            0,
        },
    });
}

test "rust.flow who proves a trait by an impl owes the lifetimes that every trait above it asks for" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{
            "fn f<'a>(x:&'a i32){go::<&'a i32>()} trait St:'static{} impl<T> St for &'static T{} fn go<S>() where &'static S:St{}",
            1,
        },
        .{ "fn f<'a>(x:&'static &'a i32){go(x)} trait St:'static{} impl<T> St for &'static T{} fn go<S:St>(x:S){}", 0 },
        .{
            "fn f<'a>(x:&'a i32){go::<&'static &'a i32>()} trait St:'static{} impl<T> St for &'static T{} fn go<S:St>(){}",
            1,
        },
        .{
            "fn f<'a>(x:&'a i32){let y=go::<&'static fn(&'a i32)>;} trait St:'static{} impl<T> St for &'static T{} fn go<S:St>(){}",
            1,
        },
        .{
            "fn f<'a>(x:&'a i32){go::<&'a i32>()} trait Su:'static{} trait St:Su{} impl<T> Su for &'static T{} impl<T> St for &'static T{} fn go<S>() where &'static S:St{}",
            1,
        },
        .{
            "fn f<'a>(x:&'a i32){go::<&'a i32>()} trait St<'b>{} impl<'b,T:'b> St<'b> for W<T>{} struct W<T>(T); trait Se:'static{} impl<T:'static> Se for W<T>{} fn go<S>() where W<S>:Se{}",
            1,
        },
        .{
            "fn f<'a,'b>(x:&'a i32,y:&'b i32){go::<&'a i32>(x,y)} struct W<T>(T); trait Se<'b>:'b{} impl<'b,T> Se<'b> for &'b T{} fn go<'b,S>(x:S,y:&'b i32) where &'b S:Se<'b>{}",
            0,
        },
        .{
            "fn f<'a>(x:&'a i32,y:&'static i32){go::<&'a i32>(x,y)} struct W<T>(T); trait Se<'b>:'b{} impl<'b,T> Se<'b> for &'b T{} fn go<'b,S>(x:S,y:&'b i32) where &'b S:Se<'b>{}",
            0,
        },
        .{
            "fn f<'a>(x:&'a i32){go::<'static,&'a i32>(x)} struct W<T>(T); trait Se<'b>:'b{} impl<'b,T> Se<'b> for &'b T{} fn go<'b,S>(x:S) where &'b S:Se<'b>,'b:'b{}",
            1,
        },
        .{
            "fn f<'a>(x:&'a i32){let y=W(x);} trait St:'static{} impl<T> St for &'static T{} struct W<S>(S) where &'static S:St;",
            1,
        },
        .{
            "fn f<'a>(x:&'a i32){go(W(x))} trait St:'static{} impl<T> St for &'static T{} trait M{} impl<S> M for W<S> where &'static S:St{} struct W<S>(S); fn go<T:M>(x:T){}",
            1,
        },
    });
}

// Every code was checked against rustc.
test "rust.flow a pointer cast changes lifetimes, but none that a method table knows, and a coercion none" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f<'a,'b>(x:*mut (dyn Sn+'a))->*mut (dyn Sn+'b){x as _} auto trait Sn{} auto trait Sy{}", 1 },
        .{ "fn f<'a,'b>(x:*mut (dyn Sn+'a))->*mut (dyn Sn+'b) where 'a:'b{x as _} auto trait Sn{} auto trait Sy{}", 0 },
        .{
            "fn f<'a,'b>(x:*mut (dyn Sn+'a))->*mut W<dyn Sy+'b>{x as _} struct W<T:?S>(T); auto trait Sn{} auto trait Sy{}",
            1,
        },
        .{
            "fn f<'a,'b:'a>(x:*mut (dyn Sn+'b))->*mut W<dyn Sy+'a>{x as _} struct W<T:?S>(T); auto trait Sn{} auto trait Sy{}",
            0,
        },
        .{ "fn f<'a,'b:'a>(x:*mut (dyn Sn+'b))->*const (dyn Sy+'a){x as _} auto trait Sn{} auto trait Sy{}", 0 },
        .{ "fn f<'a,'b>(x:*mut (dyn Q+Sn+'a))->*mut (dyn Sn+'b){x as _} trait Q{} auto trait Sn{} auto trait Sy{}", 1 },
        .{
            "fn f<'a,'b>(x:*mut (dyn Q+Sn+'a))->*mut W<dyn Q+'b>{x as _} trait Q{} struct W<T:?S>(T); auto trait Sn{} auto trait Sy{}",
            1,
        },
        .{
            "fn f<'a:'b,'b>(x:*mut (dyn Q+Sn+'a))->*mut W<dyn Q+'b>{x as _} trait Q{} struct W<T:?S>(T); auto trait Sn{} auto trait Sy{}",
            0,
        },
        .{
            "fn f<'a:'b,'b>(x:*const (dyn Q<'a>))->*const W<dyn Q<'b>>{x as _} trait Q<'a>{} struct W<T:?S>(T); auto trait Sn{} auto trait Sy{}",
            1,
        },
        .{
            "fn f<'a:'b,'b>(x:*const (dyn Q<'a>))->*const W<dyn Q<'a>+'b>{x as _} trait Q<'a>{} struct W<T:?S>(T); auto trait Sn{} auto trait Sy{}",
            0,
        },
        .{
            "fn f<'a:'b,'b>(x:*const (dyn Q<'a>+Sn))->*const W<dyn Q<'b>>{x as _} trait Q<'a>{} struct W<T:?S>(T); auto trait Sn{} auto trait Sy{}",
            1,
        },
        .{
            "fn f<'a>(x:*const (dyn Q<'a>))->*const V<dyn Q<'static>>{x as _} trait Q<'a>{} struct V<T:?S>{t:<T as I>::O} trait I{type O:?S;} impl<T:?S> I for T{type O=T;} auto trait Sn{} auto trait Sy{}",
            1,
        },
        .{
            "fn f<'a>(x:*const (dyn Q<'a>))->*const V<dyn Q<'a>>{x as _} trait Q<'a>{} struct V<T:?S>{t:<T as I>::O} trait I{type O:?S;} impl<T:?S> I for T{type O=T;} auto trait Sn{} auto trait Sy{}",
            0,
        },
        .{
            "fn f<'a,'b>(x:*const (dyn Q<'a>))->*const (&'b u8,u8){x as _} trait Q<'a>{} auto trait Sn{} auto trait Sy{}",
            0,
        },
        .{ "fn f<'a,'b>(x:*const &'a dyn Q)->*const &'b dyn Q{x as _} trait Q{} auto trait Sn{} auto trait Sy{}", 0 },
        .{ "fn f<'a,'b>(x:*const &'a dyn Q)->*const &'b u8{x as _} trait Q{} auto trait Sn{} auto trait Sy{}", 0 },
        .{
            "fn f<'a,'b>(x:*const (dyn Q<O=&'a u8>+'static+Sn))->*const W<dyn Q<O=&'b u8>+'static>{x as _} trait Q{type O;} struct W<T:?S>(T); auto trait Sn{} auto trait Sy{}",
            1,
        },
        .{ "fn f<'a,'b>(x:*mut &'a u8)->*const &'b u8{x}", 1 },
        .{ "fn f<'a:'b,'b>(x:*mut &'a u8)->*const &'b u8{x}", 0 },
        .{ "fn f<'a,'b>(x:*mut &'a u8)->*const &'b u8{x as *const &'b u8}", 0 },
        .{ "fn f<'a,'b>(x:*const &'a u8)->*const &'b u8{x as *const &'b u8}", 0 },
        .{ "fn f<'a,'b>(x:*const &'a u8)->*const &'b u8{x as _}", 0 },
        .{ "fn f<'a,'b>(x:*mut &'a u8)->*mut &'b u8{x as _}", 0 },
        .{ "fn f<'a,'b>(x:&'a mut &'a u8)->*mut &'b u8{x as _}", 1 },
        .{ "fn f<'a,'b>(x:&'a mut &'a u8)->*const &'b u8{x as _}", 1 },
        .{ "fn f<'a,'b>(x:&'a &'a u8)->*const &'b u8{x as _}", 1 },
        .{ "fn f<'a,'b>(x:&'a [&'a u8;2])->*const &'b u8{x as _}", 1 },
        .{ "fn f<'a,'b>(x:*mut V<&'a u8>)->*const V<&'b u8>{x as _} struct V<T>(T);", 0 },
        .{ "fn f<'a,'b>(x:*const [&'a u8])->*const [&'b u8]{x as _}", 0 },
        .{ "fn f<'a,'b>(x:*mut [&'a u8])->*const [&'b u8]{x as _}", 0 },
        .{ "fn f<'a,'b>(x:*mut (dyn Q<'a>+'a))->*const (dyn Q<'b>+'a){x} trait Q<'a>{}", 1 },
        .{ "fn f<'a>(x:*mut &'a u8){let _:*const &'static u8=x;}", 1 },
        .{ "fn f<'a,'b>(x:&'a u8)->&'b u8{x as _}", 1 },
        .{ "fn f<'a,'b>(x:&'a u8)->&'b u8{x as &'b u8}", 1 },
        .{ "fn f<'a,'b>(x:*const [&'a u8;2])->*const [&'b u8]{x as _}", 0 },
        .{ "fn f<'a:'b,'b>(x:*const [&'a u8;2])->*const [&'b u8]{x as _}", 0 },
        .{ "fn f<'a,'b>(x:*const [&'a u8;2])->*const &'b u8{x as _}", 0 },
        .{ "fn f<'a:'b,'b>(x:&'a [&'a u8;2])->*const &'b u8{x as _}", 0 },
        .{ "fn f<'a:'b,'b>(x:&'a mut [&'a u8;2])->*mut &'b u8{x as _}", 0 },
        .{ "fn f<'a,'b>(x:&'a mut [&'a u8;2])->*mut &'b u8{x as _}", 1 },
        .{ "fn f<'a:'b,'b>(x:&'a mut &'a u8)->*mut &'b u8{x as _}", 1 },
        .{ "fn f<'a:'b,'b>(x:&'a mut &'a u8)->*const &'b u8{x as _}", 0 },
        .{ "fn f<'a>(x:&'a mut &'a u8)->*mut &'a u8{x as _}", 0 },
        .{ "fn f<'a,'b>(x:&'a mut &'a u8)->*mut &'b u8{x as *mut &'a u8 as _}", 0 },
        .{ "fn f<'a,'b>(x:&'a mut &'a u8)->*mut &'b u8{x as *mut _ as _}", 0 },
        .{ "fn f<'a,'b,T:Q+'a>(x:*const T)->*const (dyn Q+'b){x as _} trait Q{}", 1 },
        .{
            "fn f<'a,'b>(x:*const V<'a>)->*const (dyn Q<'b>+'a){x as _} trait Q<'a>{} struct V<'a>(&'a u8); impl<'a> Q<'a> for V<'a>{}",
            1,
        },
        .{
            "fn f<'a,'b>(x:&'a V<'a>)->*const (dyn Q<'b>+'a){x as _} trait Q<'a>{} struct V<'a>(&'a u8); impl<'a> Q<'a> for V<'a>{}",
            1,
        },
    });
}

// Every code was checked against rustc.
test "rust.flow a copy has the lifetimes of the impl, and a trait's opaque type those of the header" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{
            "fn f<'a,'b>(x:&'static i32,y:&'a i32){let v=Q(x,y); let u=v; let _:&'b i32=u.0;} struct Q<T,U>(T,U); impl<T:C> C for Q<T,T>{}",
            1,
        },
        .{
            "fn f<'a,'b>(x:&'static i32,mut y:&'a i32){let mut z=x; let v=Q::<*mut _,*mut _>(&mut z,&mut y); let u=v; let _:*mut &'a i32=u.1; let _:*mut &'static i32=u.0;} struct Q<T,U>(T,U); impl<T:C> C for Q<T,T>{}",
            1,
        },
        .{
            "fn f<'a>(x:&'static i32,y:&'a i32)->&'a i32{let v=Q(x,y); let u=v; let _w=v; u.0} struct Q<T,U>(T,U); impl<T:C> C for Q<T,T>{}",
            0,
        },
        .{
            "fn f<'a>(x:&'static i32,y:&'a i32)->&'static i32{let v=Q(x,y); let u=v; u.0} struct Q<T,U>(T,U); impl<T:C,U:C> C for Q<T,U>{}",
            0,
        },
        .{
            "fn f<'a,'b,T:for<'r> W<'r>>(){e(<T as W<'a>>::h(),<T as W<'b>>::h())} fn e<X>(_:X,_:X){} trait W<'a:'a>{fn h()->impl S+use<Self>;}",
            1,
        },
        .{
            "fn f<'a,'b,T:for<'r> W<'r>>(){e(<T as W<'a>>::h(),<T as W<'b>>::h())} fn e<X>(_:X,_:X){} trait W<'a>{fn h()->impl S+use<'a,Self>;}",
            1,
        },
        .{
            "fn f<'a,'b,T:W>(){e(T::h::<'a>(),T::h::<'b>())} fn e<X>(_:X,_:X){} trait W{fn h<'a:'a>()->impl S+use<Self>;}",
            0,
        },
    });
}

// Every code was checked against rustc.
test "rust.flow a projection's value hides what its arguments owe" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{
            "fn g<'a,'b>(){f::<'a,'b>(());} trait N{type X;} impl<T> N for T{type X=();}  fn f<'a,'b>(_:<&'a &'b () as N>::X) where 'a:'a,'b:'b{}",
            1,
        },
        .{
            "fn g(){let x=4u8; let y; {let z=5u8; y=f(&z,());} *y;} trait N{type X;} impl<T> N for T{type X=();}  fn f<'a,'b>(s:&'b u8,_:<&'a &'b () as N>::X)->&'a u8{s}",
            597,
        },
        .{
            "fn g<'a,T>(x:&'a T)->&'static T{let f:fn(_,&'a T)->&'static T=foo; f(&&(),x)}  fn foo<'a,'b,T>(_:&'a &'b (),v:&'b T)->&'a T{v}",
            1,
        },
        .{
            "fn g<'a,'b>(x:&'a str)->&'b str{(e as fn(_)->_)(x)}  trait Tn<T>{type G;} impl<T,U> Tn<T> for U{type G=T;} fn e<'a,'b>(x:&'a str)-><&'b &'a () as Tn<&'b str>>::G{x}",
            1,
        },
        .{
            "fn f<'x>(i:&'x str){let x:O<<&'x str as L>::I<'static>>=O::N;} trait L{type I<'a> where Self:'a;} impl L for &str{type I<'a>=() where Self:'a;}  enum O<T>{N,Y(T)}",
            1,
        },
        .{
            "fn f<'x>(i:&'x str){let x:O<<&'x str as L>::I<'x>>=O::N;} trait L{type I<'a> where Self:'a;} impl L for &str{type I<'a>=() where Self:'a;}  enum O<T>{N,Y(T)}",
            0,
        },
        .{
            "fn f<'x>(i:&'x str){i.n()} trait L{type I<'a> where Self:'a; fn n<'a>(&'a self)->Self::I<'a>;} impl L for &str{type I<'a>=() where Self:'a; fn n<'a>(&'a self){}}",
            0,
        },
        .{
            "fn f(i:&'static str){t(i)} trait L{type I<'a> where Self:'a;} impl L for &str{type I<'a>=() where Self:'a;}  fn t<I:L>(_:I) where for<'a> I::I<'a>:Mk{} trait Mk{} impl Mk for (){} impl Mk for u8{}",
            0,
        },
        .{
            "fn f<'x>(i:&'x str){t(i)} trait L{type I<'a>;} impl L for &str{type I<'a>=();}  fn t<I:L>(_:I) where for<'a> I::I<'a>:Mk{} trait Mk{} impl Mk for (){} impl Mk for u8{}",
            0,
        },
        .{
            "fn f<T>(){let x:O<<T as L>::I<'static>>=O::N;} trait L{type I<'a> where Self:'a;} impl<T> L for T{type I<'a>=u8 where Self:'a;} enum O<T>{N,Y(T)}",
            1,
        },
        .{
            "fn g<'a,'b>(x:&'a str)->&'b str{let f:fn(_)->_=e; f(x)} trait Tn<T>{type G;} impl<T,U> Tn<T> for U{type G=T;} fn e<'a,'b>(x:&'a str)-><&'b &'a () as Tn<&'b str>>::G{x}",
            1,
        },
        .{
            "fn g<'a,'b>(x:&'a str)->&'b str{let f:fn(&'a str)->&'b str=e; f(x)} trait Tn<T>{type G;} impl<T,U> Tn<T> for U{type G=T;} fn e<'a,'b>(x:&'a str)-><&'b &'a () as Tn<&'b str>>::G{x}",
            1,
        },
        .{
            "fn g<'a,'b>(x:&'a str)->&'b str{(e as fn(&'a str)->&'b str)(x)} trait Tn<T>{type G;} impl<T,U> Tn<T> for U{type G=T;} fn e<'a,'b>(x:&'a str)-><&'b &'a () as Tn<&'b str>>::G{x}",
            1,
        },
        .{
            "fn g<'a,'b>(x:&'a str)->&'b str{e(x)} trait Tn<T>{type G;} impl<T,U> Tn<T> for U{type G=T;} fn e<'a,'b>(x:&'a str)-><&'b &'a () as Tn<&'b str>>::G{x}",
            1,
        },
        .{
            "fn f<'x>(i:&'x str){let x:O<<&'x str as L>::I<'static>>=O::N;} trait L{type I<'a> where Self:'a;} impl L for &str{type I<'a>=();} enum O<T>{N,Y(T)}",
            1,
        },
        .{
            "fn f<T>(){let x:O<<T as L>::I<'static>>=O::N;} trait L{type I<'a> where Self:'a;} impl<T> L for T{type I<'a>=u8;} enum O<T>{N,Y(T)}",
            1,
        },
    });
    // For any lifetime: only a gap refuses these.
    try sources(false, [_]struct { enum { refused }, []const u8, u16 }{
        .{
            .refused,
            "fn g(i:&str){t(i);}  trait L{type I<'a> where Self:'a;} impl L for &str{type I<'a>=() where Self:'a;} fn t<I>(_:I) where I:L,for<'a> I::I<'a>:Mk{} trait Mk{} impl Mk for (){} impl Mk for u8{}",
            521,
        },
        .{
            .refused,
            "fn f<'x>(i:&'x str){t(i)} trait L{type I<'a> where Self:'a;} impl L for &str{type I<'a>=() where Self:'a;}  fn t<I:L>(_:I) where for<'a> I::I<'a>:Mk{} trait Mk{} impl Mk for (){} impl Mk for u8{}",
            521,
        },
        .{
            .refused,
            "fn f<'x>(i:&'x str){t(i)} trait L{type I<'a> where Self:'a;} impl L for &str{type I<'a>=() where Self:'a;}  fn t<I:L>(_:I) where for<'a> I:L<I<'a>=()>{}",
            521,
        },
        .{
            .refused,
            "fn f<T>(i:T){t(i)} trait L{type I<'a> where Self:'a;} impl<T> L for T{type I<'a>=u8 where Self:'a;}  fn t<I:L>(_:I) where for<'a> I::I<'a>:Mk{} trait Mk{} impl Mk for (){} impl Mk for u8{}",
            1,
        },
        .{
            .refused,
            "fn f<T>(){t::<T>()} fn t<I>() where for<'a> I:Tr<'a>{} trait Tr<'a>{} impl<'a,T:'a> Tr<'a> for T{}",
            1,
        },
    });
}

// Every code was checked against rustc.
test "rust.flow an alias that names a type twice gives both places one lifetime" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{
            "fn f<'a>(x:&'a u32,s:&'static u32)->&'static u32{let ((y,_z),):(Ref<u32>,)=((s,x),); y} type Ref<'a,T>=(&'a T,&'a T);",
            1,
        },
        .{
            "fn f<'a>(x:&'a u32,s:&'static u32)->&'static u32{let ((y,_z),):(Two<&u32>,)=((s,x),); y} type Two<T>=(T,T);",
            1,
        },
        .{
            "fn f<'a>(x:&'a u32,s:&'static u32)->&'static u32{let ((y,_z),):(Two<_>,)=((s,x),); y} type Two<T>=(T,T);",
            1,
        },
        .{
            "fn f<'a>(x:&'a u32,s:&'static u32)->&'static u32{let ((y,_z),):(N<u32>,)=((s,x),); y} type N<'a,'b,T>=(&'a T,&'b T);",
            0,
        },
        .{ "fn f<'a>(x:&'a u32,s:&'static u32)->&'static u32{let ((y,_z),):((_,_),)=((s,x),); y}", 0 },
        .{ "fn f<'a>(x:&'a u32,s:&'static u32)->&'static u32{let ((y,_z),):((&u32,&u32),)=((s,x),); y}", 0 },
        .{
            "fn f<'a>(x:&'a u32,s:&'static u32)->&'static u32{let (p,q):(Two<_>,Two<_>)=((s,s),(x,x)); p.0} type Two<T>=(T,T);",
            0,
        },
        .{
            "fn f(){let b=4; let x:P<Two<_>>=m(&b);} type Two<T>=(T,T); struct P<T>(*mut T); fn m<'b>(x:&'b u32)->P<(&'static u32,&'b u32)>{loop{}}",
            597,
        },
        .{
            "fn f(){let b=4; let x:Two<_>=m(&b);} type Two<T>=(T,T); fn m<'b>(x:&'b u32)->(&'static u32,&'b u32){loop{}}",
            0,
        },
        .{
            "fn f(){let b=4; let x:P<(_,_)>=m(&b);} struct P<T>(*mut T); fn m<'b>(x:&'b u32)->P<(&'static u32,&'b u32)>{loop{}}",
            0,
        },
        .{ "fn f<'a>(x:fn(&'a u8,&'static u8)){let y:P<F<_>>=P(x);} type F<T>=fn(T,T); struct P<T>(T);", 0 },
        .{ "fn f<'a>(x:P<fn(&'a u8,&'static u8)>){let y:P<F<_>>=x;} type F<T>=fn(T,T); struct P<T>(*mut T);", 1 },
        .{ "fn f<'a>(x:P<fn(&'a u8,&'static u8)>){let y:P<fn(_,_)>=x;} struct P<T>(*mut T);", 0 },
        .{
            "fn f<'a>(x:P<(&'a u8,&'static u8)>){g::<Two<_>>(x);} type Two<T>=(T,T); struct P<T>(*mut T); fn g<T>(x:P<T>){}",
            1,
        },
        .{ "fn f<'a>(x:P<(&'a u8,&'static u8)>){g::<(_,_)>(x);} struct P<T>(*mut T); fn g<T>(x:P<T>){}", 0 },
        .{ "fn f<'a>(x:&'a u8){let g=|y:Two<&u8>|*y.0; g((x,x));} type Two<T>=(T,T);", 0 },
        .{ "fn f<'a>(x:&'a u8){let g=|y:Two<&u8>|{let mut z=y.0; z=y.1;}; g((x,x));} type Two<T>=(T,T);", 0 },
        .{
            "fn f<'a>(x:P<(&'a u8,&'static u8)>){let g=|y:P<Two<_>>|{}; g(x);} type Two<T>=(T,T); struct P<T>(*mut T);",
            1,
        },
    });
}

test "rust.flow a type written in a body is well formed" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f<T>(){let _=O::N::<W<T>>;} struct W<T:'static>(T); enum O<T>{N,Y(T)}", 1 },
        .{ "fn f<T>(){let x=O::N::<W<T>>;} struct W<T:'static>(T); enum O<T>{N,Y(T)}", 1 },
        .{ "fn f<T>(){let x:O<W<T>>=O::N;} struct W<T:'static>(T); enum O<T>{N,Y(T)}", 1 },
        .{ "fn f<T>(){let _:O<W<T>>=O::N;} struct W<T:'static>(T); enum O<T>{N,Y(T)}", 1 },
        .{ "fn f<T>(){let x:O<W<T>>;} struct W<T:'static>(T); enum O<T>{N,Y(T)}", 1 },
        .{ "fn f<T>(){O::N::<W<T>>;} struct W<T:'static>(T); enum O<T>{N,Y(T)}", 1 },
        .{ "fn f<'a>(x:&'a u8){let _=O::N::<W<&'a u8>>;} struct W<T:'static>(T); enum O<T>{N,Y(T)}", 1 },
        .{ "fn f<'a>(x:&'a u8){let _=O::N::<W<&'a u8>>;} struct W<T:'static>(T); enum O<T>{N,Y(T)}", 1 },
        .{ "fn f<'a>(x:&'a u8){let _=O::<W<&'a u8>>::N;} struct W<T:'static>(T); enum O<T>{N,Y(T)}", 1 },
        .{ "fn f<'a>(x:&'a u8){let _=O::Y::<W<&'a u8>>;} struct W<T:'static>(T); enum O<T>{N,Y(T)}", 1 },
        .{
            "fn f<T>(x:T){let _=Q::<T,W<T>>{x,y:O::N};} struct W<T:'static>(T); struct Q<T,U>{x:T,y:O<U>} enum O<T>{N,Y(T)}",
            1,
        },
        .{
            "fn f<T>(x:T){Q::<T,W<T>>{x,y:O::N};} struct W<T:'static>(T); struct Q<T,U>{x:T,y:O<U>} enum O<T>{N,Y(T)}",
            1,
        },
        .{ "fn f<'a>(x:&'a u8){let _=P::<W<&'a u8>>;} struct W<T:'static>(T); struct P<T>(*const T);", 1 },
        .{ "fn f<T>(){let _=P::<W<T>>;} struct W<T:'static>(T); struct P<T>(*const T);", 1 },
        .{ "fn f<T>(){let _=(P::<W<T>>,1);} struct W<T:'static>(T); struct P<T>(*const T);", 1 },
        .{ "fn f<T>(){match P::<W<T>> {_=>{}}} struct W<T:'static>(T); struct P<T>(*const T);", 1 },
        .{ "fn f<T>(){let _=p::<W<T>>;} struct W<T:'static>(T); fn p<T>(){}", 1 },
        .{ "fn f<T>(){let _=P::<W<T>>::C;} struct W<T:'static>(T); struct P<T>(T); impl<T> P<T>{const C:u8=1;}", 1 },
        .{ "fn f<T>(){let _=0 as *const W<T>;} struct W<T:'static>(T);", 1 },
        .{ "fn f<T>(){0 as *const W<T>;} struct W<T:'static>(T);", 1 },
        .{
            "fn f<T:'static>(){let x:O<W<T>>=O::N; let _=P::<W<T>>;} struct W<T:'static>(T); enum O<T>{N,Y(T)} struct P<T>(*const T);",
            0,
        },
        .{ "fn f<T:B>(){let x:O<W<T>>=O::N;} trait B:'static{} struct W<T:'static>(T); enum O<T>{N,Y(T)}", 0 },
        .{ "fn f(){let x:O<W<u8>>=O::N; let y:O<W<_>>=O::Y(W(1u8));} struct W<T:'static>(T); enum O<T>{N,Y(T)}", 0 },
        .{ "fn f<T:'static>(t:T){let y:O<W<_>>=O::Y(W(t));} struct W<T:'static>(T); enum O<T>{N,Y(T)}", 0 },
        .{ "fn f<'a,T:'a>(t:&'a T){let x:O<R<T>>=O::Y(R(t));} struct R<'a,T:'a>(&'a T); enum O<T>{N,Y(T)}", 0 },
        .{ "fn f<T>(t:T){let x:O<R<T>>=O::Y(R(&t));} struct R<'a,T:'a>(&'a T); enum O<T>{N,Y(T)}", 0 },
        .{
            "fn f<T:I>(){let x:O<W<T::X>>=O::N;} trait I{type X:'static;} struct W<T:'static>(T); enum O<T>{N,Y(T)}",
            0,
        },
        .{
            "fn f<T>(){let x:O<<W<T> as I>::X>=O::N;} struct W<T:'static>(T); trait I{type X;} impl<T> I for W<T>{type X=u8;} enum O<T>{N,Y(T)}",
            1,
        },
        .{
            "fn f<T:'static>(){let x:O<<W<T> as I>::X>=O::N;} struct W<T:'static>(T); trait I{type X;} impl<T> I for W<T>{type X=u8;} enum O<T>{N,Y(T)}",
            0,
        },
        .{
            "fn f<T>(){<W<T> as I>::X::g();} struct W<T:'static>(T); trait I{type X;} impl<T> I for W<T>{type X=R;} struct R; impl R{fn g(){}}",
            1,
        },
        .{
            "fn f<'a,T>(x:&W<'a,T>){<W<'a,T> as I>::X::g();} struct W<'a,T:'a>(&'a T); trait I{type X;} impl<'a,T> I for W<'a,T>{type X=R;} struct R; impl R{fn g(){}}",
            0,
        },
        .{
            "fn f<'a,T:G>(x:&W<'a,T>){<W<'a,T> as I>::X::g();} trait G{fn g();} impl<T:G> G for &T{fn g(){}} struct W<'a,T:'a>(&'a T); trait I{type X;} impl<'a,T> I for W<'a,T>{type X=&'a T;}",
            0,
        },
        .{ "fn f<T:I>(){let x:O<W<T::X>>=O::N;} trait I{type X;} struct W<T:'static>(T); enum O<T>{N,Y(T)}", 1 },
        .{ "fn f<T>(t:&T){let g=|x:O<W<T>>|{};} struct W<T:'static>(T); enum O<T>{N,Y(T)}", 0 },
        .{ "fn f<T>(){let g=||->O<W<T>>{loop{}};} struct W<T:'static>(T); enum O<T>{N,Y(T)}", 0 },
        .{ "fn f<T>(){let g=||->O<W<T>>{loop{}}; g();} struct W<T:'static>(T); enum O<T>{N,Y(T)}", 1 },
        .{ "fn f<T>(){let g=||{let y:O<W<T>>=O::N;};} struct W<T:'static>(T); enum O<T>{N,Y(T)}", 1 },
        .{ "fn f<T>(){let g=|x|{let y:O<W<T>>=x;};} struct W<T:'static>(T); enum O<T>{N,Y(T)}", 0 },
        .{ "fn f<'a>(){let g=|x:O<W<&'a u8>>|{};} struct W<T:'static>(T); enum O<T>{N,Y(T)}", 1 },
        .{ "fn f<T>(){let g:fn(O<W<T>>);} struct W<T:'static>(T); enum O<T>{N,Y(T)}", 1 },
        .{ "fn f<T>(x:T){let _=Q::<T,T>{x,y:O::N};} struct Q<T,U>{x:T,y:O<U>} enum O<T>{N,Y(T)}", 0 },
        .{ "fn f<T>(x:T){let _=Q{x,y:O::N::<u8>};} struct Q<T,U>{x:T,y:O<U>} enum O<T>{N,Y(T)}", 0 },
        .{ "fn f<T>(x:T){let _=Q::<T,u8>{x:x,y:O::N};} struct Q<T,U>{x:T,y:O<U>} enum O<T>{N,Y(T)}", 0 },
        .{ "fn f<T>(){let x:O<&'static T>=O::N;} enum O<T>{N,Y(T)}", 1 },
        .{ "fn f<T>(){let x:&'static T;}", 1 },
        .{ "fn f<T>(){O::N::<&'static T>;} enum O<T>{N,Y(T)}", 1 },
        .{ "fn f<'a,T>(){O::N::<&'a T>;} enum O<T>{N,Y(T)}", 1 },
        .{ "fn f<T>(){let x:fn(&'static T);}", 1 },
        .{ "fn f<T>(){let x:O<&'static [T]>=O::N;} enum O<T>{N,Y(T)}", 1 },
        .{ "fn f<T>(){let x:O<*const dyn Q<T>>=O::N;} trait Q<T:'static>{} enum O<T>{N,Y(T)}", 0 },
        .{ "fn f<T>(){let x:O<fn()->&'static T>=O::N;} enum O<T>{N,Y(T)}", 1 },
        .{ "fn f<T>(){let g=|x:&'static T|{};}", 0 },
        .{
            "#![feature(adt_const_params,unsized_const_params,generic_const_parameter_types)] fn f<'a,const N:&'a u32>(){let b:&'static u32=N;}",
            1,
        },
        .{
            "#![feature(adt_const_params,unsized_const_params,generic_const_parameter_types)] fn f<'a,const N:&'static u32>(){let b:&'a u32=N;}",
            0,
        },
        .{
            "#![feature(adt_const_params,unsized_const_params,generic_const_parameter_types)] fn f<'a,const N:&'static u32>()->&'static u32{N}",
            0,
        },
        .{
            "#![feature(adt_const_params,unsized_const_params,generic_const_parameter_types)] fn f<'a,const N:&'a u32>()->&'a u32{N}",
            0,
        },
    });
}

test "rust.flow a bound for every lifetime asks for the longest one" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f<'a>(x:&'a u8){t(x)} fn t<T>(_:T) where for<'b> T:'b{}", 1 },
        .{ "fn f<T>(x:T){t(x)} fn t<T>(_:T) where for<'b> T:'b{}", 1 },
        .{ "fn f<T:'static>(x:T){t(x)} fn t<T>(_:T) where for<'b> T:'b{}", 0 },
        .{ "fn f(x:&'static u8){t(x)} fn t<T>(_:T) where for<'b> T:'b{}", 0 },
        .{ "fn f<'a>(x:&'a u8){let g=||t(x); g()} fn t<T>(_:T) where for<'b> T:'b{}", 1 },
    });
}

test "rust.flow a constant block shows its errors, whatever lifetimes its value gets" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f<T>()->u8{const{t::<T>();0}} const fn t<T:'static>(){}", 1 },
        .{ "fn f<T:'static>()->u8{const{t::<T>();0}} const fn t<T:'static>(){}", 0 },
        .{ "fn f<'a>()->u8{const{t::<&'a u8>();0}} const fn t<T:'static>(){}", 1 },
        .{ "fn f<'a>()->&'a u8{const{t::<&'a u8>()}} const fn t<T:'static>()->T{loop{}}", 1 },
        .{
            "fn f<'a>()->V<'a>{const{n::<'a>()}} struct V<'a>(fn(&'a u8)->&'a u8); const fn n<'a>()->V<'a>{V(i)} fn i<'a>(x:&'a u8)->&'a u8{x}",
            0,
        },
    });
}

test "rust.flow an object owes the bounds of the items that it lists" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{
            "fn f(p:&mut dyn Pa<U=Bx<dyn Un>>)->u8 {p.go()} trait Un:'static{} struct Bx<T:?S>(*const T); impl Un for Bx<dyn Un>{} trait Pa{type U:Un; fn go(&mut self)->u8;}",
            0,
        },
        .{
            "fn f<'a>(p:&mut dyn Pa<U=&'a u8>)->u8 {p.go()} trait Un{} impl<'a> Un for &'a u8{} trait Pa{type U:Un; fn go(&mut self)->u8;}",
            0,
        },
        .{
            "fn f<'a>(p:&mut dyn Pa<U=&'a u8>)->u8 {p.go()} trait Un{} impl Un for &'static u8{} trait Pa{type U:Un; fn go(&mut self)->u8;}",
            1,
        },
    });
}

test "rust.flow an auto trait holds by an impl for a type that an item lists" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{
            "fn f() {is::<L>()} trait Any{} auto trait Sy{} trait K{type T:?S;} struct L(Au<L>); struct P<T:?S>(*const T); struct Au<X:K>(P<X::T>); impl K for L{type T=dyn Any;} impl Sy for P<dyn Any>{} fn is<T:Sy>(){}",
            0,
        },
        .{
            "fn f() {is::<&mut L>()} trait Any{} auto trait Sy{} trait K{type T:?S;} struct L(Au<L>); struct P<T:?S>(*const T); struct Au<X:K>(P<X::T>); impl K for L{type T=dyn Any;} impl Sy for P<dyn Any>{} fn is<T:Sy>(){}",
            0,
        },
        .{
            "fn f() {is::<L>()} trait Any{} auto trait Sy{} trait K{type T:?S;} struct L(Au<L>); struct P<T:?S>(*const T); struct Au<X:K>(P<X::T>); impl K for L{type T=<u8 as K>::T;} impl K for u8{type T=dyn Any;} impl Sy for P<dyn Any>{} fn is<T:Sy>(){}",
            0,
        },
        .{
            "fn f<'a>(x:&'a u8) {is(L(x,Au(P(&raw const x))))} auto trait Sy{} trait K{type T;} struct L<'a>(&'a u8,Au<L<'a>>); struct P<T>(*const T); struct Au<X:K>(P<X::T>); impl<'a> K for L<'a>{type T=&'a u8;} impl Sy for P<&'static u8>{} fn is<T:Sy>(_:T){}",
            1,
        },
    });
}

test "rust.flow an auto trait holds whatever the item of a generic type is" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{
            "fn f<'a,T:K<'a>>(x:&'a u8,y:T::E) {is::<L<T::E>>(L(y))} auto trait Sy{} trait K<'a>{type E:Sy;} struct L<T>(T); fn is<T:Sy>(_:T){}",
            0,
        },
        .{
            "fn f<'a,T:K<'a>>(x:&'a u8,y:L<&'a dyn OfSy<O=T::E>>) {is(y)} auto trait Sy{} trait OfSy:Sy{type O;} trait K<'a>{type E:Sy;} impl<'x,T:Sy+?S> Sy for &'x T{} struct L<T>(T); fn is<T:Sy>(_:T){}",
            0,
        },
    });
}

test "rust.flow a size can rest on an impl for one lifetime" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{
            "fn f(n:u8)->Rs<P<&'static u8>> {Rs::No(n)} enum Rs<T>{Ok(T),No(u8)} trait Bk{type T;} impl Bk for &'static u8{type T=Self;} struct P<B:Bk>{t:B::T}",
            0,
        },
        .{
            "fn f(n:u8)->Rs<P<&'static u8>> {Rs::No(n)} enum Rs<T>{Ok(T),No(u8)} trait Bk{type T;} impl Bk for &'static u8{type T=Self;} struct P<B:Bk>{b:B,t:Q<B>} struct Q<B:Bk>{t:B::T}",
            0,
        },
    });
}

test "rust.flow asking what a drop ends can make lifetimes" {
    const ls = "'a,'b,'c,'d,'e,'f,'g,'h,'i,'j,'k,'l,'m,'n,'o,'p,'q,'r,'s,'t";
    const m = " fn mk<T:G>(t:&mut T)->W<'_,T>{loop{}} struct W<'x,T:G>(T::V<'x>) where T:'x; trait Tr<" ++
        ls ++
        ">{} trait G{type V<'x>:for<" ++
        ls ++
        "> Tr<" ++
        ls ++
        "> where Self:'x;}";
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f<T:G>(mut t:T){let w=mk(&mut t);}" ++ m, 0 },
        .{ "fn f<T:G>(mut t:T){let w=mk(&mut t); mk(&mut t);}" ++ m, 499 },
    });
}

test "rust.flow a borrowed constant lives forever" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f()->&'static [i32] {const S:&[i32]=&[1,-2]; S}", 0 },
        .{ "fn f()->&'static [i32] {&[1,-2]}", 0 },
        .{ "fn f()->&'static [(i32,[i32;2])] {const N:i32=-3; &[(N,[1,-2])]}", 0 },
        .{ "fn f()->&'static [E] {&[E::A,E::B(3),E::C{x:-1}]} enum E{A,B(i32),C{x:i32}}", 0 },
        .{ "fn f()->&'static [W;1] {&[W]} struct W;", 0 },
        .{ "fn f()->&'static P {&P(N[0])} const N:[W;1]=[W]; struct W; struct P(W);", 508 },
        .{ "fn f()->&'static P {&P(N[0].0)} const N:[(W,i32);1]=[(W,1)]; struct W; struct P(W);", 508 },
        .{ "fn f()->&'static P {&P(N[0].1)} const N:[(W,i32);1]=[(W,1)]; struct W; struct P(i32);", 0 },
        .{ "fn f()->&'static [(i32,&'static [i32;2]);2] {&[(1,&[2,3]),(4,&[5,6])]}", 0 },
        .{ "fn f()->&'static R {&R{a:1,b:(2,-3)}} struct R{a:i32,b:(i32,i32)}", 0 },
        .{ "fn f()->&'static R {&N} struct R{a:i32} const N:R=R{a:1};", 0 },
        .{ "fn f()->&'static [i32;8] {&[7;8]}", 0 },
        .{ "fn f<T>()->&'static [T] where T:'static {&[]}", 0 },
        .{ "fn f<T>()->&'static mut [T;0] where T:'static {&mut []}", 0 },
        .{ "fn f()->&'static O {&O::N} enum O{N,S(Own)} struct Own(i32);", 0 },
        .{ "fn f()->&'static R {&R{g:h,s:&[1,2]}} struct R{g:fn()->i32,s:&'static [i32]} fn h()->i32{1}", 0 },
        .{ "fn f(n:i32)->&'static R {&R{a:n}} struct R{a:i32}", 515 },
        .{ "fn f()->&'static R {&g()} struct R{a:i32} fn g()->R{R{a:1}}", 515 },
        // The borrowed place starts at a constant.
        .{ "fn f()->&'static [i32;2] {const N:R=R{a:[1,2]}; &N.a} struct R{a:[i32;2]}", 0 },
        .{ "fn f()->&'static i32 {const N:R=R{a:[1,2]}; &N.a[1]} struct R{a:[i32;2]}", 0 },
        .{ "fn f(i:usize)->&'static i32 {const N:R=R{a:[1,2]}; &N.a[i]} struct R{a:[i32;2]}", 0 },
        .{ "fn f(i:usize)->&'static i32 {&[1,2,3][i]}", 0 },
        .{ "fn f()->&'static i32 {&(1,2).0}", 0 },
        .{ "fn f()->&'static i32 {&R{a:1}.a} struct R{a:i32}", 0 },
        .{ "fn f()->&'static i32 {const N:&R=&R{a:1}; &N.a} struct R{a:i32}", 0 },
        .{ "fn f()->&'static u32 {const N:U=U{a:1}; unsafe{&N.a}} union U{a:u32,b:i32}", 0 },
        .{ "fn f()->&'static U {&U{a:1}} union U{a:u32,b:i32}", 0 },
        .{ "fn f()->&'static &'static i32 {const N:R=R{a:1}; &&N.a} struct R{a:i32}", 0 },
        .{ "fn f()->&'static &'static i32 {&&[1,2][1]}", 0 },
        .{
            "fn f()->&'static i32 {(1,2).g()} trait G{fn g(&self)->&i32;} impl G for (i32,i32){fn g(&self)->&i32{&self.0}}",
            0,
        },
        .{
            "fn f()->&'static mut [i32;0] {[].g()} trait G{fn g(&mut self)->&mut Self;} impl G for [i32;0]{fn g(&mut self)->&mut Self{self}}",
            0,
        },
        .{ "fn f()->&'static mut [[i32;2];0] {const N:[[i32;2];0]=[]; &mut N}", 0 },
        .{ "fn f(n:i32)->&'static i32 {&R{a:1,b:n}.a} struct R{a:i32,b:i32}", 515 },
        .{ "fn f()->&'static i32 {&(Own(1),2).1} struct Own(i32); impl D for Own{fn release(&mut self){}}", 515 },
        .{
            "fn f()->&'static i32 {const N:(Own,i32)=(Own(1),2); &N.1} struct Own(i32); impl D for Own{fn release(&mut self){}}",
            515,
        },
        .{ "fn f()->&'static mut i32 {&mut 1}", 515 },
        .{ "fn f()->&'static mut () {&mut ()}", 515 },
        .{ "fn f()->&'static mut [i32;0] {&mut ([],1).0}", 515 },
        // A value that reads another constant.
        .{ "fn f()->&'static (i32,) {const N:R=R{a:1}; &(N.a,)} struct R{a:i32}", 0 },
        .{ "fn f()->&'static [i32;2] {&[N[0],2]} const N:[i32;2]=[1,2];", 0 },
        .{ "fn f()->&'static R {&R{a:1,..N}} struct R{a:i32,b:i32} const N:R=R{a:1,b:2};", 0 },
        .{ "fn f()->&'static R {&R{a:1,..R{a:2,b:3}}} struct R{a:i32,b:i32}", 0 },
        .{ "fn f()->&'static &'static i32 {&&*&1}", 0 },
        .{ "fn f<const N:usize>()->&'static usize {&N}", 0 },
        .{ "fn f<T:G>()->&'static i32 {&T::N} trait G{const N:i32;}", 0 },
        .{ "fn f()->&'static (u32,) {const N:U=U{a:1}; unsafe{&(N.a,)}} union U{a:u32,b:i32}", 515 },
        .{ "fn f()->&'static (i32,) {const N:&R=&R{a:1}; &(N.a,)} struct R{a:i32}", 515 },
        .{ "fn f()->&'static (i32,) {&(*&1,)}", 515 },
        .{ "fn f()->&'static (i32,) {&(N[5],)} const N:[i32;2]=[1,2];", 515 },
        .{ "fn f(i:usize)->&'static (i32,) {&(N[i],)} const N:[i32;2]=[1,2];", 515 },
        .{ "fn f(i:usize)->&'static &'static i32 {&&[1,2][i]}", 515 },
        .{ "fn f()->&'static &'static i32 {static S:i32=1; &&S}", 515 },
        .{ "fn f()->&'static &'static Own {&&Own(1)} struct Own(i32); impl D for Own{fn release(&mut self){}}", 515 },
        // Work that cannot fail.
        .{ "fn f()->&'static i32 {&(1+2)}", 0 },
        .{ "fn f()->&'static i32 {const N:i32=2; &(N+1)}", 0 },
        .{ "fn f()->&'static i32 {const N:i32=1; &-N}", 0 },
        .{ "fn f()->&'static i32 {&(1<<3)}", 0 },
        .{ "fn f()->&'static i32 {&(1/2)}", 0 },
        .{ "fn f()->&'static i32 {const N:i32=2; &(1/N)}", 0 },
        .{ "fn f()->&'static i32 {&(1/-1)}", 0 },
        .{ "fn f()->&'static i32 {const N:i32=1; &(N/-1)}", 0 },
        .{ "fn f()->&'static u32 {&(7u32%4)}", 0 },
        .{ "fn f()->&'static bool {&!true}", 0 },
        .{ "fn f()->&'static bool {&(1<2)}", 0 },
        .{ "fn f()->&'static u8 {&(5u32 as u8)}", 0 },
        .{ "fn f()->&'static *const i32 {&(4usize as *const i32)}", 0 },
        .{ "fn f()->&'static *const i32 {&(&4 as *const i32)}", 0 },
        .{ "fn f()->&'static fn()->i32 {&(g as fn()->i32)} fn g()->i32{1}", 0 },
        .{ "fn f()->&'static i32 {&{1}}", 0 },
        .{ "fn f()->&'static i32 {&{const N:i32=1; N}}", 0 },
        .{ "fn f()->&'static i32 {&const{g()}} const fn g()->i32{1}", 0 },
        .{ "fn f()->&'static i32 {&(1/0)}", 515 },
        .{ "fn f(n:i32)->&'static i32 {&(1/n)}", 515 },
        .{ "fn f<const N:usize>()->&'static usize {&(8/N)}", 515 },
        .{ "fn f()->&'static i32 {&(1/(1+1))}", 515 },
        .{ "fn f()->&'static bool {&(true&&false)}", 515 },
        .{ "fn f()->&'static i32 {&{let x=1; x}}", 515 },
        .{ "fn f()->&'static i32 {&if true {1} else {2}}", 515 },
        .{ "fn f()->&'static usize {&(&4 as *const i32 as usize)}", 515 },
        .{ "fn f()->&'static i32 {&g()} const fn g()->i32{1}", 515 },
        .{
            "#![feature(staged_api)] #![stable(feature=\"q\",since=\"1.0.0\")] fn f()->&'static i32 {&g()} #[rustc_promotable] #[rustc_const_stable(feature=\"q\",since=\"1.0.0\")] #[stable(feature=\"q\",since=\"1.0.0\")] const fn g()->i32{1}",
            0,
        },
        // What the value holds decides, not what its type could hold.
        .{
            "fn f()->&'static Option<Own> {&Option::None} enum Option<T>{None,Some(T)} struct Own(i32); impl D for Own{fn release(&mut self){}}",
            0,
        },
        .{
            "fn f()->&'static W {&W(O::N,1)} struct W(O,i32); enum O{N,S(Own)} struct Own(i32); impl D for Own{fn release(&mut self){}}",
            0,
        },
        .{
            "fn f()->&'static i32 {&W{o:O::N,n:1}.n} struct W{o:O,n:i32} enum O{N,S(Own)} struct Own(i32); impl D for Own{fn release(&mut self){}}",
            0,
        },
        .{ "fn f()->&'static W {&W(O::N)} struct W(O); enum O{N,S(i32)} impl D for W{fn release(&mut self){}}", 515 },
        // The statements of a block run where it is borrowed. Its value is the constant.
        .{ "fn f(n:i32)->&'static i32 {&{let x=n; 2}}", 0 },
        .{ "fn f()->&'static i32 {&{g(); 2}} fn g(){}", 0 },
        .{ "fn f(n:i32)->&'static i32 {&{if n==1 {return &3;} 2}}", 0 },
        .{ "fn f(mut n:i32)->&'static i32 {&{n+=1; 2}}", 0 },
        .{ "fn f()->&'static (i32,i32) {&({g(); 2},1)} fn g(){}", 0 },
        .{ "fn f()->&'static i32 {&({g(); (1,2)}).0} fn g(){}", 0 },
        .{ "fn f()->&'static &'static i32 {&{g(); &2}} fn g(){}", 0 },
        .{ "fn f()->&'static &'static i32 {&&{g(); 2}} fn g(){}", 0 },
        .{ "fn f(n:i32)->&'static i32 {&{while n==1 {} 2}}", 0 },
        .{ "fn f(n:i32)->&'static i32 {&{let x=&n; (*x,2).1}}", 515 },
        .{ "fn f()->&'static i32 {loop{let r=&{g(); 2}; return r}} fn g(){}", 0 },
        .{ "fn f(n:i32)->&'static i32 {&'a:{if n==1 {break 'a 2} 3}}", 515 },
        // A pattern borrows as `&` does.
        .{ "fn f()->&'static (i32,i32) {match (1,2) {ref x=>x}}", 0 },
        .{ "fn f()->&'static i32 {match (1,2) {(ref x,_)=>x}}", 0 },
        .{ "fn f()->&'static i32 {match (1,2) {(ref x,y)=>x}}", 0 },
        .{ "fn f()->(&'static i32,&'static i32) {match (1,2) {(ref x,ref y)=>(x,y)}}", 0 },
        .{ "fn f()->(&'static i32,&'static i32) {let (ref x,ref y)=(1,2); (x,y)}", 0 },
        .{ "fn f()->&'static i32 {let (ref x,y)=(1,2); x}", 0 },
        .{ "fn f()->&'static i32 {match O::S(1) {O::S(ref x)=>x,O::N=>&2}} enum O{S(i32),N}", 0 },
        .{ "fn f()->&'static i32 {match N {O::S(ref x)=>x,O::N=>&2}} enum O{S(i32),N} const N:O=O::S(1);", 0 },
        .{ "fn f()->&'static i32 {match 1 {ref x if *x==1=>x,_=>&2}}", 0 },
        .{ "fn f()->&'static i32 {match 1 {1=>&2,ref x=>x}}", 0 },
        .{ "fn f()->&'static i32 {match [1,2] {[ref x,..]=>x}}", 0 },
        .{ "fn f()->&'static [i32] {match [1,2] {[_,ref x@..]=>x}}", 0 },
        .{ "fn f()->&'static i32 {match N {R{a:ref x}=>x}} struct R{a:i32} const N:R=R{a:1};", 0 },
        .{ "fn f()->&'static i32 {let R{a:ref x}=N; x} struct R{a:i32} const N:R=R{a:1};", 0 },
        .{
            "fn f()->&'static i32 {let R{ref a,..}=N; a} struct R{a:i32,b:Sample} struct Sample; const N:R=R{a:1,b:Sample};",
            0,
        },
        .{ "fn f()->&'static i32 {if let O::S(ref x)=O::S(1) {x} else {&2}} enum O{S(i32),N}", 0 },
        .{ "fn f()->&'static i32 {let O::S(ref x)=O::S(1) else {return &2}; x} enum O{S(i32),N}", 0 },
        .{ "fn f()->&'static i32 {match N.a {ref x=>x}} struct R{a:i32} const N:R=R{a:1};", 0 },
        .{ "fn f()->&'static i32 {let ref x=N.a; x} struct R{a:i32} const N:R=R{a:1};", 0 },
        .{ "fn f()->&'static i32 {match {g(); 1} {ref x=>x}} fn g(){}", 0 },
        .{ "fn f()->&'static i32 {let ref x={g(); 1}; x} fn g(){}", 0 },
        .{ "fn f()->&'static i32 {let y@ref x=1; x}", 0 },
        .{ "fn f()->&'static i32 {match 1 {ref x|ref x=>x}}", 0 },
        .{ "fn f()->&'static i32 {let ref x=1+2; x}", 0 },
        .{ "fn f()->i32 {let g=||->i32 {let r:&'static i32=&1; *r}; g()}", 0 },
        .{ "fn f()->i32 {let g=|n:i32|->i32 {let r:&'static i32=&n; *r}; g(1)}", 597 },
        .{ "fn f()->&'static i32 {let ref x=(1,2).0; x}", 0 },
        .{ "fn f()->&'static R {let ref x=R(1); x} struct R(i32); impl D for R{fn release(&mut self){}}", 515 },
        .{
            "fn f()->&'static O {let ref x=N; x} enum O{A,B(Dr)} struct Dr; impl D for Dr{fn release(&mut self){}} const N:O=O::A;",
            0,
        },
        .{ "fn f(n:i32)->&'static i32 {match (n,2) {(_,ref x)=>x}}", 515 },
        // The value of a constant decides, not its type. That of a trait's constant is not known.
        .{
            "fn f()->&'static O {&N} enum O{A,B(Dr)} struct Dr; impl D for Dr{fn release(&mut self){}} const N:O=O::A;",
            0,
        },
        .{
            "fn f()->&'static O {&N} enum O{A,B(Dr)} struct Dr; impl D for Dr{fn release(&mut self){}} const N:O=O::B(Dr);",
            515,
        },
        .{
            "fn f()->&'static O {&N} enum O{A,B(Dr)} struct Dr; impl D for Dr{fn release(&mut self){}} const N:O={let x=O::A; x};",
            0,
        },
        .{
            "fn f()->&'static O {&N} enum O{A,B(Dr)} struct Dr; impl D for Dr{fn release(&mut self){}} const N:O=match 1 {1=>O::A,_=>O::B(Dr)};",
            515,
        },
        .{
            "fn f()->&'static O {&N} enum O{A,B(Dr)} struct Dr; impl D for Dr{fn release(&mut self){}} const N:O=match 1 {1=>O::A,_=>O::A};",
            0,
        },
        .{ "fn f()->&'static O {&const{O::A}} enum O{A,B(Dr)} struct Dr; impl D for Dr{fn release(&mut self){}}", 0 },
        .{
            "fn f()->&'static O {&const{N}} enum O{A,B(Dr)} struct Dr; impl D for Dr{fn release(&mut self){}} const N:O=O::A;",
            0,
        },
        .{
            "fn f()->&'static O {&Sample::N} enum O{A,B(Dr)} struct Dr; impl D for Dr{fn release(&mut self){}} trait T{const N:O;} struct Sample; impl T for Sample{const N:O=O::A;}",
            515,
        },
        .{
            "fn f()->&'static (O,i32) {&(N,1)} enum O{A,B(Dr)} struct Dr; impl D for Dr{fn release(&mut self){}} const N:O=O::A;",
            0,
        },
        .{
            "fn f()->&'static O {&N.0} enum O{A,B(Dr)} struct Dr; impl D for Dr{fn release(&mut self){}} const N:(O,D2)=(O::A,D2(1)); struct D2(i32);",
            0,
        },
        .{
            "fn f<T:'static>()->&'static P<T> {&P::<T>::N} struct P<T>(Option<T>); enum Option<T>{None,Some(T)} impl<T> P<T>{const N:P<T>=P(Option::None);}",
            0,
        },
        .{
            "fn f()->&'static [O;2] {&N} enum O{A,B(Dr)} struct Dr; impl D for Dr{fn release(&mut self){}} const N:[O;2]=[O::A,O::A];",
            0,
        },
        .{
            "fn f()->&'static R {&N} struct R{a:O,b:i32} enum O{A,B(Dr)} struct Dr; impl D for Dr{fn release(&mut self){}} const N:R=R{b:2,..M}; const M:R=R{a:O::A,b:1};",
            0,
        },
        .{
            "fn f()->&'static O {&N} enum O{A,B(Dr)} struct Dr; impl D for Dr{fn release(&mut self){}} const N:O=M.0; const M:(O,i32)=(O::A,1);",
            0,
        },
    });
}

test "rust.flow the type of a let without a value has to be well formed" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f<T:'static>() {let _:&'static T;}", 0 },
        .{ "fn f<'a,'b:'a>(x:&'a u8,y:&'b u8) {let _:&'a &'b u8;}", 0 },
        .{ "fn f<T>() {let _:V<T>;} struct V<T>(T); impl<T> D for V<T>{fn release(&mut self){}}", 0 },
        .{ "fn f<T:?S>() {let _:T;}", 0 },
        .{ "fn f()->u8 {C} const C:u8={let _:&'static u8; 1};", 0 },
    });
    try sources(false, [_]struct { enum { refused }, []const u8, u16 }{
        .{ .refused, "fn f<T>() {let _:&'static T;}", 310 },
        .{ .refused, "fn f<'a,'b>(x:&'a u8,y:&'b u8) {let _:&'a &'b u8;}", 521 },
        .{ .refused, "fn f<T>() {let (_,_):(u8,&'static T);}", 310 },
        .{ .refused, "fn f<T>() {let (a,_):(u8,&'static T);}", 310 },
        .{ .refused, "fn f<T>() {let _:S<T>;} struct S<T:'static>(T);", 310 },
        .{ .refused, "fn f<'a>(x:&'a u8) {let _:S<&'a u8>;} struct S<T:'static>(T);", 521 },
        .{ .refused, "fn f<T>() {let c=||{let _:&'static T;};}", 310 },
        .{ .refused, "fn f<T>() {return; let _:&'static T;}", 310 },
    });
}

test "rust.flow what a closure writes keeps the lifetimes of the function around it" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f<'a,'b:'a>() {||{None::<&'a &'b i32>;};} enum Option<T>{None,Some(T)} use Option::None;", 0 },
        .{ "fn f<'a:'a,'b:'a>() {||{None::<&'a &'b i32>;};} enum Option<T>{None,Some(T)} use Option::None;", 0 },
        .{ "fn f<'a,'b>(_:&'a &'b i32) {||{None::<&'a &'b i32>;};} enum Option<T>{None,Some(T)} use Option::None;", 0 },
        .{ "fn f<'a,T:'a>() {||{None::<&'a T>;};} enum Option<T>{None,Some(T)} use Option::None;", 0 },
        .{ "fn f<'a,T>(_:&'a T) {||{None::<&'a T>;};} enum Option<T>{None,Some(T)} use Option::None;", 0 },
        .{ "fn f<'a>(x:&'a i32) {let c=||{let y:&'a i32=x;}; c()}", 0 },
        .{ "fn f<'a>(x:&'a i32)->&'a i32 {let c=||{let y:&'a i32=x; y}; c()}", 0 },
        .{ "fn f<'a,'b:'a>(x:&'b i32) {let c=||{let d=||{let y:&'a i32=x;}; d()}; c()}", 0 },
        .{ "fn f<'a>(x:&'a i32) {let c=|z:&'a i32|{let y:&'a i32=z;}; c(x)}", 0 },
        .{ "fn f<'a>(x:&'a i32) {let c=|z:&'a i32,w:&i32|{let y:&'a i32=z;}; let n=1; c(x,&n)}", 0 },
        .{ "fn f<'a>(x:&'a i32) {let c=|w:&i32,z:&'a i32|{let y:&'a i32=z;}; {let n=1; c(&n,x)} let n=2; c(&n,x)}", 0 },
        .{
            "fn f<'a>(x:&'a i32)->&'a i32 {k(|z:&i32|z,x)} fn k<'a,F:FnOnce(&'a i32)->&'a i32>(g:F,x:&'a i32)->&'a i32 {g(x)}",
            0,
        },
        .{ "fn f<T:'static>() {None::<&'static T>;} enum Option<T>{None,Some(T)} use Option::None;", 0 },
        .{ "impl<'a> W<'a>{fn f(x:&'a i32) {let c=||{Self{x};}; c()}} struct W<'a>{x:&'a i32}", 0 },
        .{
            "impl<S> Li for Ta<S>{fn f(s:u8)->Ta<S>{Ta::n(s)}} struct Ta<S:'static>(S); impl<S:'static> Ta<S>{fn n(s:u8)->Ta<S>{loop{}}} trait Li{fn f(s:u8)->Self;}",
            0,
        },
        .{ "fn f<S:'static>() {Ta::<S>::n()} struct Ta<S:'static>(S); impl<S> Ta<S>{fn n(){}}", 0 },
    });
    try sources(false, [_]struct { enum { refused }, []const u8, u16 }{
        .{ .refused, "fn f<'a,'b>() {None::<&'a &'b i32>;} enum Option<T>{None,Some(T)} use Option::None;", 521 },
        .{ .refused, "fn f<'a,'b>() {||{None::<&'a &'b i32>;};} enum Option<T>{None,Some(T)} use Option::None;", 521 },
        .{
            .refused,
            "fn f<'a:'a,'b:'b>() {||{None::<&'a &'b i32>;};} enum Option<T>{None,Some(T)} use Option::None;",
            521,
        },
        .{
            .refused,
            "fn f<'a:'a,'b>() {||{None::<&'a &'b i32>;};} enum Option<T>{None,Some(T)} use Option::None;",
            521,
        },
        .{ .refused, "fn f<'a,T>() {||{None::<&'a T>;};} enum Option<T>{None,Some(T)} use Option::None;", 309 },
        .{ .refused, "fn f<S>() {Ta::<S>::n()} struct Ta<S:'static>(S); impl<S> Ta<S>{fn n(){}}", 310 },
        .{ .refused, "fn f<'a>(x:&'a u8) {Ta::<&'a u8>::n()} struct Ta<S:'static>(S); impl<S> Ta<S>{fn n(){}}", 521 },
        .{ .refused, "fn f<T>() {None::<&'static T>;} enum Option<T>{None,Some(T)} use Option::None;", 310 },
        .{ .refused, "fn f<'a,'b>(x:&'b i32) {let c=||{let y:&'a i32=x;}; c()}", 521 },
        .{ .refused, "fn f<'a,'b>(x:&'b i32) {let c=||{let d=||{let y:&'a i32=x;}; d()}; c()}", 521 },
        .{ .refused, "fn f<'a>(x:i32) {let c=||{let y:&'a i32=&x;}; c()}", 597 },
        .{ .refused, "fn f<'a>(x:&'a i32) {let c=|z:&'a i32,w:&i32|{let y:&'a i32=w;}; let n=1; c(x,&n)}", 521 },
        .{ .refused, "fn f<'a>(x:&'a i32) {let c=|z:&'a i32|{}; let n=1; c(&n)}", 597 },
        .{
            .refused,
            "impl W<'_>{fn f<F:FnOnce(W<'_>)>(g:F) {k(|w|{g(Self{x:w.x})})}} struct W<'a>{x:&'a mut &'a i32} fn k<F:FnOnce(W<'_>)>(g:F) {loop{}}",
            521,
        },
    });
}

test "rust.flow a borrowed constant keeps the lifetimes that its value names" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f<'a>(_:&'a i32)->&'static &'static i32 {&&N} const N:i32=1;", 0 },
        .{
            "fn f<'a:'static>()->&'static fn(&'a i32)->&'a i32 {&(h as fn(&'a i32)->&'a i32)} fn h<'a>(x:&'a i32)->&'a i32{x}",
            0,
        },
        .{ "fn f<'a>(_:&'a i32)->&'static dyn Fn(i32)->i32 {&|x|x+1}", 0 },
        .{ "fn f<'a>(x:&'a i32)->&'static Option<&'a i32> {&Option::None::<&'a i32>} enum Option<T>{None,Some(T)}", 0 },
        .{
            "fn f<'a>(x:&'a i32){let y:&i32=&Sample::<'a>::N;} struct Sample<'a>(&'a i32); impl<'a> Sample<'a>{const N:i32=1;}",
            0,
        },
        .{
            "fn f<'a>()->&'static i32 {&Sample::<'a>::N} struct Sample<'a>(&'a i32); impl<'a> Sample<'a>{const N:i32=1;}",
            0,
        },
        .{
            "fn f<T:'static>()->&'static [&'static dyn Q] {&[&N::<T>(None)]} struct N<T>(Option<T>); enum Option<T>{None,Some(T)} use Option::None; trait Q{} impl<T> Q for N<T>{}",
            0,
        },
    });
    try sources(false, [_]struct { enum { refused }, []const u8, u16 }{
        .{ .refused, "fn f<'a,'b>(){let c=&|x:&'a i32|->&'b i32{x};}", 521 },
        .{
            .refused,
            "fn f<T>()->&'static [&'static dyn Q] {&[&N::<T>(None)]} struct N<T>(Option<T>); enum Option<T>{None,Some(T)} use Option::None; trait Q{} impl<T> Q for N<T>{}",
            310,
        },
        .{
            .refused,
            "fn f<'a>(x:&'a i32){let y:&Option<&'static i32>=&Option::None::<&'a i32>;} enum Option<T>{None,Some(T)}",
            521,
        },
        .{
            .refused,
            "fn f<'a>()->&'static i32 {&Sample::<'a>::N} struct Sample<'a>(&'a i32); impl Sample<'static>{const N:i32=1;}",
            521,
        },
    });
}

test "rust.flow a struct takes the fields it does not name from its base" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f(r:R)->R {R{a:Own(1),..r}} struct R{a:Own,b:Own,c:i32} struct Own(i32);", 0 },
        .{ "fn f(r:R)->(R,Own) {(R{a:Own(1),..r},r.a)} struct R{a:Own,b:Own,c:i32} struct Own(i32);", 0 },
        .{ "fn f(r:R)->(R,Own) {(R{a:Own(1),..r},r.b)} struct R{a:Own,b:Own,c:i32} struct Own(i32);", 382 },
        .{ "fn f(r:&R)->R {R{a:Own(1),b:Own(2),..*r}} struct R{a:Own,b:Own,c:i32} struct Own(i32);", 0 },
        .{ "fn f(r:&R)->R {R{a:Own(1),..*r}} struct R{a:Own,b:Own,c:i32} struct Own(i32);", 507 },
        .{ "fn f()->R {R{a:Own(1),..g()}} struct R{a:Own,b:Own,c:i32} struct Own(i32); fn g()->R{loop{}}", 0 },
        .{ "fn f()->[Own;3] {const N:Own=Own(1); [N;3]} struct Own(i32);", 0 },
        .{ "fn f(x:&mut i32)->i32 {*(x as &i32)} ", 0 },
    });
}

test "rust.flow a super let lives as long as a temporary in its place" {
    // Checked against rustc by hand: the leading space keeps the unstable syntax from the oracle.
    try sources(false, [_]struct { []const u8, u16 }{
        .{ " fn f(x:Own)->i32 {let p={super let y=x; &y}; p.0} struct Own(i32);", 0 },
        .{ " fn f(x:Own)->i32 {let p={let y=x; &y}; p.0} struct Own(i32);", 597 },
        .{ " fn f(x:Own)->i32 {let p=(1,{super let mut y=x; &mut y}); p.1.0} struct Own(i32);", 0 },
        .{ " fn f(x:Own)->i32 {g({super let y=x; &y})} fn g(x:&Own)->i32{x.0} struct Own(i32);", 0 },
        .{ " fn f(x:Own)->i32 {let p=g({super let y=x; &y}); p.0} fn g(x:&Own)->&Own{x} struct Own(i32);", 597 },
        .{
            " fn f()->i32 {match {super let mut y=g(&Own(1)); &mut y} {z=>h(z)}} fn g<'a>(x:&'a Own)->V<'a>{V(x)} fn h(x:&mut V)->i32{(x.0).0} struct V<'a>(&'a Own); struct Own(i32); impl D for Own{fn release(&mut self){}} impl D for V<'_>{fn release(&mut self){}}",
            0,
        },
        .{
            " fn f()->i32 {h({super let mut y=g(&Own(1)); &mut y})} fn g<'a>(x:&'a Own)->V<'a>{V(x)} fn h(x:&mut V)->i32{(x.0).0} struct V<'a>(&'a Own); struct Own(i32); impl D for Own{fn release(&mut self){}} impl D for V<'_>{fn release(&mut self){}}",
            0,
        },
        .{
            " fn f()->i32 {let z={super let mut y=g(&Own(1)); &mut y}; h(z)} fn g<'a>(x:&'a Own)->V<'a>{V(x)} fn h(x:&mut V)->i32{(x.0).0} struct V<'a>(&'a Own); struct Own(i32); impl D for Own{fn release(&mut self){}} impl D for V<'_>{fn release(&mut self){}}",
            716,
        },
        .{
            " fn f()->i32 {let z=h({super let mut y=g(&Own(1)); &mut y}); z} fn g<'a>(x:&'a Own)->V<'a>{V(x)} fn h(x:&mut V)->i32{(x.0).0} struct V<'a>(&'a Own); struct Own(i32); impl D for Own{fn release(&mut self){}} impl D for V<'_>{fn release(&mut self){}}",
            0,
        },
    });
}

test "rust.flow let _ ends its value before the temporaries that made it" {
    const items =
        " struct W<'a>(&'a i32); impl<'a> D for W<'a>{fn release(&mut self){}} struct G(i32); impl D for G{fn release(&mut self){}} impl G{fn w(&self)->W<'_>{W(&self.0)}} fn g()->G{G(1)}";
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f(){let _=g().w();}" ++ items, 0 },
        .{ "fn f(){let _=(g().w(),1);}" ++ items, 0 },
        .{ "fn f(){let _=&g();}" ++ items, 0 },
        .{ "fn f(){let _:W<'static>=g().w();}" ++ items, 716 },
        .{ "fn f(){let x; let _={x=g().w(); 1}; x.0;}" ++ items, 716 },
    });
}

test "rust.flow a closure captures the parts of a place that it uses" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f(s:&V)->i32 {let g=|| s.a+s.c.1; g()} struct V{a:i32,b:Own,c:(i32,i32)} struct Own(i32);", 0 },
        .{
            "fn f(s:&mut V)->i32 {let a=&mut s.a; let g=|| s.c.0; let r=g(); *a=r; r} struct V{a:i32,b:Own,c:(i32,i32)} struct Own(i32);",
            0,
        },
        .{
            "fn f(s:&mut V)->i32 {let a=&mut s.c; let g=|| s.c.0; let r=g(); a.0=r; r} struct V{a:i32,b:Own,c:(i32,i32)} struct Own(i32);",
            502,
        },
        .{
            "fn f(s:&mut V) {let mut g=|| {s.a=3; s.c.0+=1;}; g(); s.a=4; g()} struct V{a:i32,b:Own,c:(i32,i32)} struct Own(i32);",
            506,
        },
        .{
            "fn f(s:&mut V) {let mut g=|| s.a=3; g(); s.c.0=4; g()} struct V{a:i32,b:Own,c:(i32,i32)} struct Own(i32);",
            0,
        },
        .{ "fn f(s:&V) {let mut g=|| s.a=3; g()} struct V{a:i32,b:Own,c:(i32,i32)} struct Own(i32);", 596 },
        .{ "fn f(s:V)->Own {let g=|| s.b; let n=s.a; g()} struct V{a:i32,b:Own,c:(i32,i32)} struct Own(i32);", 0 },
        .{ "fn f(s:V)->Own {let g=|| s.b; g(); s.b} struct V{a:i32,b:Own,c:(i32,i32)} struct Own(i32);", 382 },
        .{
            "fn f(s:V)->i32 {let g=move || s.c.0; let o=s.b; g()} struct V{a:i32,b:Own,c:(i32,i32)} struct Own(i32);",
            0,
        },
        .{ "fn f(s:&V)->Own {let g=|| s.b; g()} struct V{a:i32,b:Own,c:(i32,i32)} struct Own(i32);", 507 },
        .{
            "fn f(s:&V)->i32 {let g=|| {let h=|| s.a+s.c.0; h()}; g()} struct V{a:i32,b:Own,c:(i32,i32)} struct Own(i32);",
            0,
        },
        .{
            "fn f(mut s:V)->i32 {let mut g=|| {let mut h=|| s.c.1+=1; h()}; g(); s.c.1} struct V{a:i32,b:Own,c:(i32,i32)} struct Own(i32);",
            0,
        },
        .{
            "fn f(mut s:V)->i32 {let mut g=|| {let mut h=|| s.c.1+=1; h()}; let n=s.c.1; g(); n} struct V{a:i32,b:Own,c:(i32,i32)} struct Own(i32);",
            503,
        },
        .{
            "fn f(s:V)->i32 {let g=|| {let V{a,..}=s; a}; let o=s.b; g()} struct V{a:i32,b:Own,c:(i32,i32)} struct Own(i32);",
            0,
        },
        .{
            "fn f(s:V)->i32 {let g=|| {let _=s.b; let V{b:_,a,..}=&s; *a}; g()} struct V{a:i32,b:Own,c:(i32,i32)} struct Own(i32);",
            0,
        },
        .{
            "fn f(s:&V)->i32 {let _=s.b; let _=*s; let _=s.c.0; s.a} struct V{a:i32,b:Own,c:(i32,i32)} struct Own(i32);",
            0,
        },
        .{
            "fn f(s:V)->Own {let g=|| {let _=s; let _=s.a; 1}; let o=s.b; g(); o} struct V{a:i32,b:Own,c:(i32,i32)} struct Own(i32);",
            0,
        },
    });
}

/// `V` holds one lifetime, `W` two.
const opaques =
    " trait M{} struct V<'a>{x:&'a u8} impl<'a> M for V<'a>{} struct W<'a,'b>{x:&'a u8,y:&'b u8} impl<'a,'b> M for W<'a,'b>{} struct Own<T>(T);";

const exact = " trait M{} struct I<'a>(fn(&'a u8)->&'a u8); impl<'a> M for I<'a>{}";

test "rust.flow the value of an opaque type owes its bounds and has only lifetimes that the type captures" {
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f<'a>(x:&'a u8)->impl M {V{x}}" ++ opaques, 0 },
        .{ "fn f<'a>(x:&'a u8)->impl M+'a {V{x}}" ++ opaques, 0 },
        .{ "fn f(x:&u8)->impl M+'_ {V{x}}" ++ opaques, 0 },
        .{ "fn f(x:&'static u8)->impl M+'static {V{x}}" ++ opaques, 0 },
        .{ "fn f<'a:'static>(x:&'a u8)->impl M+'static {V{x}}" ++ opaques, 0 },
        .{ "fn f<'a,'b>(x:&'a u8,y:&'b u8)->impl M {W{x,y}}" ++ opaques, 0 },
        .{ "fn f<'a,'b:'a>(x:&'a u8,y:&'b u8)->impl M+'a {let mut p=V{x}; p=V{x:y}; p}" ++ opaques, 0 },
        .{ "fn f<'a,'b>(x:&'a i32,y:&'b i32)->impl Fn()->i32 {move|| *x+*y}", 0 },
        // Beside a projection.
        .{
            "fn f<'a,I:It>(i:I,x:&'a u8)->(I::T,impl M+'a) {(i.t(),V{x})} trait It{type T; fn t(self)->Self::T;}" ++
                opaques,
            0,
        },
        // Inside another type, and inside the bound of another opaque type.
        .{ "fn f<'a>(x:&'a u8)->Own<impl M+'a> {Own(V{x})}" ++ opaques, 0 },
        .{
            "fn f<'a>(x:&'a u8)->impl It<T=impl M+'a> {J(x)} trait It{type T;} struct J<'a>(&'a u8); impl<'a> It for J<'a>{type T=V<'a>;}" ++ opaques,
            0,
        },
    });
    try sources(false, [_]struct { []const u8, u16 }{
        // The value is invariant, so its lifetime is exactly one of the captured ones.
        .{ "fn f<'x>(x:I<'x>)->impl M+use<'x>{x}" ++ exact, 0 },
        .{ "fn f<'x,'y>(x:I<'x>)->impl M+use<'x,'y>{x}" ++ exact, 0 },
        .{ "fn f<'x,'y>(x:I<'x>)->impl M+use<'y> where 'x:'y{x}" ++ exact, 1 },
        .{ "fn f<'x,'y>(x:I<'x>)->impl M+use<'y> where 'y:'x{x}" ++ exact, 1 },
        .{ "fn f<'x,'y>(x:I<'x>)->impl M+use<'y> where 'y:'x,'x:'y{x}" ++ exact, 0 },
        .{ "fn f(x:I<'static>)->impl M+use<>{x}" ++ exact, 0 },
        .{ "fn f<'x,'y>(x:&'x u8)->impl M+use<'y> where 'x:'y{V{x}}" ++ opaques, 0 },
        .{ "fn f<'x,'y,'z>(x:&'x u8)->impl M+use<'y,'z> where 'x:'y,'x:'z{V{x}}" ++ opaques, 1 },
        .{ "fn f<'x,'y,'z>(x:&'x u8)->impl M+use<'y,'z> where 'x:'y,'y:'z{V{x}}" ++ opaques, 0 },
        .{ "fn f<'x,'y,'z>(x:&'x u8)->impl M+use<'x,'y,'z> where 'x:'y,'x:'z{V{x}}" ++ opaques, 0 },
        .{ "fn f<'x,'y,'z>(x:&'x u8)->Own<impl M+use<'y,'z>> where 'x:'y,'x:'z{Own(V{x})}" ++ opaques, 1 },
        .{
            "fn f<'a,'b,'c,T>()->impl M+use<'a,'b,'c,T> where 'a:'b,'a:'c,T:'a{t::<'_,T>()} fn t<'a,T:'a>()->V<'a>{V{x:&0}}" ++ opaques,
            0,
        },
        .{
            "fn f<'a,'b,'c,T>()->impl M+use<'a,'b,'c,T> where 'a:'b,'a:'c,T:'b{t::<'_,T>()} fn t<'a,T:'a>()->V<'a>{V{x:&0}}" ++ opaques,
            1,
        },
        .{
            "fn f<'a,'b,T>()->impl M+use<'a,'b,T> where 'a:'b,T:'b{t::<'_,T>()} fn t<'a,T:'a>()->V<'a>{V{x:&0}}" ++
                opaques,
            0,
        },
        .{ "fn f<'x,'y,'z>(x:&'x u8,y:&'x u8)->impl M+use<'y,'z> where 'x:'y,'y:'z{W{x,y}}" ++ opaques, 0 },
    });
    try sources(false, [_]struct { enum { refused }, []const u8, u16 }{
        .{ .refused, "fn f<'a>(x:&'a u8)->impl M+'static {V{x}}" ++ opaques, 1 },
        .{ .refused, "fn f(x:&u8)->Own<impl M+'static> {Own(V{x})}" ++ opaques, 1 },
        .{ .refused, "fn f<'a>(x:&'a u8,y:&u8)->impl M+'a {V{x:y}}" ++ opaques, 1 },
        .{
            .refused,
            "fn f<'a>(x:&'a u8)->impl It<T=impl M+'static> {J(x)} trait It{type T;} struct J<'a>(&'a u8); impl<'a> It for J<'a>{type T=V<'a>;}" ++ opaques,
            1,
        },
        .{ .refused, "fn f(x:u8)->impl M {V{x:&x}}" ++ opaques, 515 },
        .{ .refused, "fn f<'a>(x:&'a u8)->impl M+use<> {V{x}}" ++ opaques, 700 },
        // One lifetime of the value would have to be both.
        .{ .refused, "fn f<'a,'b>(x:&'a u8,y:&'b u8)->impl M {let mut p=V{x}; p=V{x:y}; p}" ++ opaques, 700 },
    });
}

test "rust.flow a bound repeated by a projected supertrait" {
    const items =
        \\trait View { type Read; type Item<'a>; }
        \\trait End: View { fn end<'a>(v:Self::Item<'a>)->Self::Item<'a>; }
        \\impl<T:'static> View for &T { type Read = Self; type Item<'a> = &'a T; }
        \\impl<T:'static> End for &T { fn end<'a>(v:Self::Item<'a>)->Self::Item<'a>{v} }
        \\impl<'a,T:'static> View for &'a mut T { type Read = &'a T; type Item<'b> = &'b mut T; }
    ;
    const both =
        \\where for<'d> &'static mut u8:View<Read:End>, for<'d> &'static u32:View<Read:End> {
        \\    (<<&'static mut u8 as View>::Read>::end(x), <<&'static u32 as View>::Read>::end(y))
        \\}
    ;
    try sources(false, [_]struct { []const u8, u16 }{
        .{ "fn f<'a>(x:&'a u8,y:&'a u32)->(&'a u8,&'a u32) " ++ both ++ items, 0 },
        .{ "fn f<'a>(x:&'a u8,y:&'a u32)->(&'a u8,&'static u32) " ++ both ++ items, 1 },
    });
}

test "rust.flow an opaque type captures an elided lifetime wherever the result names it" {
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const symbols = try a.create(@import("../mod.zig").names.Symbols);
    try symbols.init(a);
    const ts = try types(a);
    // Before 2024 only a lifetime that a bound names is captured.
    for ([_]struct { bool, []const u8 }{
        .{ true, "fn f(x:&u8)->impl M+'_ {V{x}}" ++ opaques },
        .{ true, "fn f(x:&u8)->Own<impl M+'_> {Own(V{x})}" ++ opaques },
        .{ false, "fn f(x:&u8)->Own<impl M> {Own(V{x})}" ++ opaques },
    }) |row| {
        errdefer debug.print("source: {s}\n", .{row[1]});
        const r = try loweredIn(
            .rust2021,
            .whole,
            a,
            ts,
            symbols,
            try mem.concat(
                a,
                u8,
                &.{
                    row[1],
                    " #[rustc_coinductive] #[lang=\"sized\"] trait S {} #[lang=\"copy\"] trait C {} #[lang=\"drop\"] trait D {fn release(&mut self);} #[lang=\"drop_glue\"] fn drop_glue<T>(_: &mut T) {}",
                },
            ),
        );
        try t.expectEqual(row[0], try r.out == .body);
    }
}

/// `I::T::T..`, and what the bounds of each level say.
fn nested(comptime depth: usize) struct { t: []const u8, bounds: []const u8 } {
    comptime var of: []const u8 = "I";
    comptime var bounds: []const u8 = "";
    inline for (0..depth) |_| {
        of = "<" ++ of ++ " as It>::T";
        bounds = bounds ++ of ++ ":It,";
    }
    return .{ .t = of, .bounds = bounds };
}

test "rust.flow a projection outlives what its innermost argument does, however deep" {
    const items = " trait It{type T;} fn need<'a,X:'a>(o:&'a u8,_x:X)->&'a u8{o}";
    inline for (.{ 2, 7, 8, 9, 20 }) |depth| {
        const p = comptime nested(depth);
        const rest = "(o:&'a u8,x:" ++ p.t ++ ")->&'a u8 where " ++ p.bounds ++ "{need(o,x)}" ++ items;
        try sources(false, [_]struct { []const u8, u16 }{.{ "fn f<'a,I:It+'a>" ++ rest, 0 }});
        try sources(false, [_]struct {
            enum { refused },
            []const u8,
            u16,
        }{.{ .refused, "fn f<'a,I:It>" ++ rest, 309 }});
    }
}

const callables =
    \\ #[lang="tuple_trait"] trait Tuple{} #[lang="fn_once"] #[rustc_paren_sugar] trait FnOnce<A> {#[lang="fn_once_output"] type Output; fn call_once(self,a:A)->Self::Output;}
    \\ #[lang="fn_mut"] #[rustc_paren_sugar] trait FnMut<A>:FnOnce<A> {fn call_mut(&mut self,a:A)->Self::Output;}
    \\ #[lang="fn"] #[rustc_paren_sugar] trait Fn<A>:FnMut<A> {fn call(&self,a:A)->Self::Output;}
;
const Lowered = struct { checked: typed.Typed, children: []const graph.Body, out: anyerror!flow.Result };

/// Runs the first function of a source, or the first method of a leading impl or trait, through flow.
pub fn lowered(a: A, ts: ty.Types, symbols: anytype, text: []const u8) !Lowered {
    return loweredIn(.rust2024, .whole, a, ts, symbols, text);
}

fn loweredIn(
    edition: @import("../ids.zig").Edition,
    part: flow.Part,
    a: A,
    ts: ty.Types,
    symbols: anytype,
    text: []const u8,
) !Lowered {
    return loweredAs("sample", edition, part, a, ts, symbols, text);
}

fn loweredAs(
    name: []const u8,
    edition: @import("../ids.zig").Edition,
    part: flow.Part,
    a: A,
    ts: ty.Types,
    symbols: anytype,
    text: []const u8,
) !Lowered {
    const rust = @import("../mod.zig");
    Input.source = text;
    const names = try a.create(rust.names.Crate);
    names.* = try rust.names.build(a, .{
        .symbols = symbols,
        .id = @fromBackingInt(0),
        .name = name,
        .file = "flow.rs",
        .read = Input.read,
        .edition = edition,
    });
    try t.expectEqual(0, names.faults().len);
    var db = try rust.items.Database(rust.names.Crate).init(
        a,
        symbols,
        ts.global,
        &.{names},
        &.{names.rows.len},
        1,
        &rust.mono.above,
    );
    var q = db.worker(a, 0);
    try q.buildIndex();
    const item = for (names.children(names.table.root)) |child| {
        if (q.kind(child) != .macro) break child;
    } else return error.MissingItem;
    const owner = if (q.kind(item) == .impl or q.kind(item) == .trait) for (names.children(item)) |child| {
        if (q.kind(child) == .assoc_fn) break child;
    } else return error.MissingMethod else item;
    const h = try rust.body.lower(a, names, owner, symbols);
    const checked = try rust.body.check(a, ts, &q, &h);
    if (checked.faults.len != 0) {
        debug.print("the body check refused it: {t}\n", .{checked.faults[0].code});
        return error.BodyFault;
    }
    // Such a term is gone once the check has ended, and then nothing can keep the body.
    if (@import("../body/stored.zig").lent(checked)) return error.GapUnsettledBody;
    var children: ArrayList(rust.graph.Body) = .empty;
    const sig = try q.signature(h.owner);
    const terms = ts.items(ts.get(sig.sig).sig.tys);
    const output = try rust.types.fold.erase(ts, terms[terms.len - 1].term());
    var cache: flow.Cache = .{};
    var out = flow.family(a, ts, &q, &cache, &h, &checked, output, edition, true, &children, part);
    for (0..names.rows.len) |i| {
        const d = try @import("../ids.zig").Def.init(@fromBackingInt(0), @intCast(i));
        if (q.kind(d) != .anon_const or !rust.check.hasBody(names, d, .anon_const)) continue;
        switch ((try @import("../flow/stored.zig").graph(&q, d, false)).*) {
            .family => {},
            .fault => |f| out = .{ .fault = f },
            .refused => |r| out = r.err,
        }
    }
    return .{ .checked = checked, .children = children.items, .out = out };
}

/// One source in tables of its own.
pub fn single(a: A, text: []const u8) !Lowered {
    const symbols = try a.create(@import("../mod.zig").names.Symbols);
    try symbols.init(a);
    return lowered(a, try types(a), symbols, text);
}

test "rust.flow the types that rustc knows by name promise what their impls ask" {
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const symbols = try a.create(@import("../mod.zig").names.Symbols);
    try symbols.init(a);
    const ts = try types(a);
    const items =
        \\<P:Sys>(P) where P::State:S; trait Sys{type State;} struct Query<D>(D); impl<D:'static> Sys for Query<D>{type State=u8;}
        \\ impl<P:Sys,R:Sys> Sys for (P,R){type State=P::State;} fn eternal<D:'static>(q:&D){}
    ;
    const set = " struct ParamSet" ++ items;
    // rustc 1.102 with `#![crate_name]`. The blaze edition is ours.
    const rows = .{
        .{ "bevy_ecs", .rust2024, "fn f<'a>(x:ParamSet<(Query<u8>,Query<&'a u8>)>) {eternal(&x.0.1.0)}" ++ set, false },
        .{ "bevy_ecs", .rust2018, "fn f<'a>(x:&ParamSet<Query<&'a u8>>) {eternal(&x.0.0)}" ++ set, false },
        .{ "bevy_ecs", .rust2024, "fn f<'a>(x:ParamSet<Query<u8>>,y:&'a u8) {eternal(&y)}" ++ set, true },
        .{ "bevy_ecs", .rust2024, "fn f<'a>(x:Set<Query<&'a u8>>) {eternal(&x.0.0)} struct Set" ++ items, true },
        .{
            "bevy_ecs",
            .rust2024,
            "fn f<'a>(x:ParamSet<&'a u8>) {eternal(&x.0)} struct ParamSet<P:Sys>(P); trait Sys{} impl Sys for &'static u8{} fn eternal<D:'static>(q:&D){}",
            true,
        },
        .{ "sample", .rust2024, "fn f<'a>(x:ParamSet<Query<&'a u8>>) {eternal(&x.0.0)}" ++ set, true },
        .{ "bevy_ecs", .blaze, "fn f<'a>(x:ParamSet<Query<&'a u8>>) {eternal(&x.0.0)}" ++ set, true },
    };
    inline for (rows, 0..) |row, i| {
        const out = try (try loweredAs(
            row[0],
            row[1],
            .whole,
            a,
            ts,
            symbols,
            try mem.concat(a, u8, &.{ row[2], markers }),
        )).out;
        if ((out == .fault) != row[3]) {
            debug.print("row {d}: {t}\n", .{ i, out });
            return error.RowFailed;
        }
    }
}

test "rust.flow an opaque result captures and the temporaries of a tail live on as the edition says" {
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const symbols = try a.create(@import("../mod.zig").names.Symbols);
    try symbols.init(a);
    const ts = try types(a);
    const guard =
        " struct M; struct G<'a>(&'a M); impl<'a> D for G<'a>{fn release(&mut self){}} impl M{fn g(&self)->G<'_>{G(self)}} impl D for M{fn release(&mut self){}} fn mk()->u8{1} fn two(g:G<'_>,n:u8)->u8{n}";
    const future = guard ++ " struct Arg(M);" ++ @import("flow/future.zig").tasks;
    const Row = struct { []const u8, bool, bool };
    var failed = false;
    // What a closure names it captures in 2018, though nothing reads it.
    for ([_]Row{
        .{ "fn f(x:&()) {on(|| {let _=x;})} fn on<F:FnOnce()+'static>(_:F){}", false, true },
        .{ "fn f(x:&()) {on(move|| {let _=x;})} fn on<F:FnOnce()+'static>(_:F){}", false, true },
        .{ "fn f(x:(M,M)) {let g=|| {let _=x.0;}; let y=x; g()} struct M;", false, true },
        .{ "fn f(x:M) {let g=|| {let _=&x;}; g(); let y=x;} struct M;", true, true },
    }) |row| {
        for ([_]@import("../ids.zig").Edition{ .rust2018, .rust2021 }, [_]bool{ row[1], row[2] }) |edition, accepted| {
            const r = try loweredIn(edition, .whole, a, ts, symbols, try mem.concat(a, u8, &.{ row[0], markers }));
            const right = if (r.out) |out| (out == .body) == accepted else |_| false;
            if (!right) {
                debug.print("row failed: {t} accepted {}, got {any}: {s}\n", .{
                    edition,
                    accepted,
                    if (r.out) |out| std.meta.activeTag(out) else |e| e,
                    row[0],
                });
            }
            failed = failed or !right;
        }
    }
    // Whether rustc accepts it in 2021 and in 2024.
    for ([_]Row{
        .{
            "fn f<'a>(m:&'a u8)->impl N+'a {let q=Q; q.e(m)} struct Q; impl Q{fn e<'a>(&self,m:&'a u8)->impl N+'a{m}} trait N{} impl<'a> N for &'a u8{}",
            true,
            false,
        },
        .{ "fn f(s:&u8)->impl N<V=&u8>{s} trait N{type V;} impl<'a> N for &'a u8{type V=&'a u8;}", true, true },
        .{
            "fn f(s:&mut u8,m:&u8){let x=e(s,m); *s=1; let y=x;} fn e<'a>(_s:&mut u8,m:&'a u8)->impl N+'a{m} trait N{} impl<'a> N for &'a u8{}",
            true,
            true,
        },
        .{
            "fn f(s:&mut u8,m:&u8){let x=e(s,m); *s=1; let y=x;} fn e<'a>(_s:&mut u8,m:&'a u8)->impl N<&'a u8>{m} trait N<T>{} impl<'a> N<&'a u8> for &'a u8{}",
            true,
            false,
        },
        .{
            "fn f(mut s:u8){let x=e(&s,1); s=2; let y=x;} fn e<F:G>(s:&u8,f:F)->impl N<V=fn(&u8)>{0u8} trait G{} trait N{type V;} impl N for u8{type V=fn(&u8);} impl G for i32{}",
            true,
            false,
        },
        // An operand ends with the call that takes it, not with the statement.
        .{ "fn f(m:M)->u8 {let k=m; two(k.g(),mk())}" ++ guard, true, true },
        .{ "fn f(m:M)->u8 {let k=m; two(k.g(),return 1)}" ++ guard, true, true },
        .{ "fn f(m:M)->u8 {let k=m; (k.g(),mk()).1}" ++ guard, false, true },
        // A future binds parameter patterns outside the written body. Only a
        // binding in the body ends before its tail temporaries in Rust 2021.
        .{ "async fn f(Arg(k):Arg)->u8 {match k.g(){G(_)=>1}}" ++ future, true, true },
        .{ "async fn f((k,):(M,))->u8 {tick().await; (k.g(),mk()).1}" ++ future, true, true },
        .{ "async fn f(Arg(m):Arg)->u8 {let k=m; (k.g(),mk()).1}" ++ future, false, true },
        .{ "fn f(){let c=async |Arg(k):Arg| {(k.g(),mk()).1};}" ++ future, true, true },
    }) |row| {
        for ([_]@import("../ids.zig").Edition{ .rust2021, .rust2024 }, [_]bool{ row[1], row[2] }) |edition, accepted| {
            const r = try loweredIn(edition, .whole, a, ts, symbols, try mem.concat(a, u8, &.{ row[0], markers }));
            const right = if (r.out) |out| (out == .body) == accepted else |_| false;
            if (!right) {
                debug.print("row failed: {t} accepted {}, got {any}: {s}\n", .{
                    edition,
                    accepted,
                    if (r.out) |out| std.meta.activeTag(out) else |e| e,
                    row[0],
                });
            }
            failed = failed or !right;
        }
    }
    if (failed) return error.RowsFailed;
}

test "rust.flow temporaries of a macro's block end by the edition of the crate that wrote it" {
    const rust = @import("../mod.zig");
    const ids = @import("../ids.zig");
    const Crates = struct {
        pub fn read(_: A, file: []const u8) anyerror![]const u8 {
            return if (mem.eql(u8, file, "macros"))
                "#[macro_export] macro_rules! tail {($e:expr)=>{{$e}}} #[macro_export] macro_rules! pick {($($e:tt)*)=>{if let 1=$($e)* {2} else {3}}}"
            else
                "fn f()->i32{macros::tail!({1})+macros::pick!(4)} extern crate macros;";
        }
    };
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const symbols = try a.create(rust.names.Symbols);
    try symbols.init(a);
    for ([_]ids.Edition{ .rust2021, .rust2024 }, [_]ids.Edition{ .rust2024, .rust2021 }) |theirs, ours| {
        const lib = try rust.names.build(a, .{
            .symbols = symbols,
            .id = @fromBackingInt(0),
            .name = "macros",
            .file = "macros",
            .read = Crates.read,
            .edition = theirs,
        });
        const app = try rust.names.build(a, .{
            .symbols = symbols,
            .id = @fromBackingInt(1),
            .name = "app",
            .file = "app",
            .read = Crates.read,
            .edition = ours,
            .libraries = &.{&lib},
        });
        try t.expectEqual(0, app.faults().len);
        const h = try rust.body.lower(a, &app, app.children(app.table.root)[0], symbols);
        var counts: [2]usize = @splat(0);
        for (h.exprs, h.expr_origins) |x, o| switch (x) {
            .if_, .block => counts[@intFromBool(!h.longTemporaries(o))] += 1,
            else => {},
        };
        // The macros write a block, an `if` and its two arms. The caller writes `{1}` and the body.
        try t.expectEqual(if (theirs == .rust2024) [2]usize{ 2, 4 } else [2]usize{ 4, 2 }, counts);
    }
}

test "rust.flow tail temporaries outlive the locals of their block before edition 2024" {
    const items =
        " #[lang=\"sized\"] trait S {} #[lang=\"copy\"] trait C {} #[lang=\"drop\"] trait D {fn release(&mut self);} #[lang=\"drop_glue\"] fn drop_glue<T>(_: &mut T) {}" ++
        " struct Own(i32); impl D for Own {fn release(&mut self){}} struct Held(i32); impl D for Held {fn release(&mut self){}}" ++
        " fn both(x:&Own,y:&Held)->i32{0}";
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const symbols = try a.create(@import("../mod.zig").names.Symbols);
    try symbols.init(a);
    const ts = try types(a);
    // Compiled by rustc 1.102, 2021 drops Own first and 2024 drops Held first.
    for ([_]@import("../ids.zig").Edition{ .rust2021, .rust2024 }) |edition| {
        const b = (try (try loweredIn(
            edition,
            .whole,
            a,
            ts,
            symbols,
            "fn f()->i32{let x=Own(1); both(&x,&Held(2))}" ++ items,
        )).out).body;
        const order = try releases(ts, &b, null);
        try t.expectEqual(edition == .rust2021, order.defs[0] < order.defs[1]);
        // The second value is still owned when the first destructor panics.
        const rest = try releases(ts, &b, order.unwind.cleanup);
        try t.expectEqual(order.defs[1], rest.defs[0]);
    }
}

/// The types of the values that end on the way from one block, and where the first
/// unwinds to. Drop flags are set exactly from the one call of two arguments on.
fn releases(ts: ty.Types, b: *const g.Body, from: ?g.Block) !struct { defs: [2]u32, unwind: g.Unwind } {
    var defs: [2]u32 = @splat(0);
    var unwind: g.Unwind = .resume_;
    var n: usize = 0;
    var live = from != null;
    var at: g.Block = from orelse .entry;
    for (0..b.blocks.len + 1) |_| switch (b.blocks[@backingInt(at)].terminator) {
        .goto => |next| at = next,
        .drop => |d| {
            at = d.target;
            if (n == 0) unwind = d.unwind;
            defs[n] = ts.get(b.locals[@backingInt(d.place.local)].ty).adt.def.raw();
            n += 1;
        },
        .switch_int => |v| at = if (live) b.targets[v.targets.start].block else v.otherwise.?,
        .call => |c| {
            at = c.target.?;
            live = true;
        },
        else => return .{ .defs = defs, .unwind = unwind },
    };
    return error.CyclicDrops;
}

pub const markers =
    " #[rustc_coinductive] #[lang=\"sized\"] trait S {} #[lang=\"unsize\"] trait Unsize<X:?S> {} #[lang=\"copy\"] trait C {} #[lang=\"drop\"] trait D {fn release(&mut self);} #[lang=\"drop_glue\"] fn drop_glue<T>(_: &mut T) {} #[lang=\"add\"] trait A<R>{fn add(self,r:R)->i32;} impl A<i32> for &i32{fn add(self,r:i32)->i32{*self+r}} #[lang=\"deref\"] trait Deref{#[lang=\"deref_target\"] type Target:?S; fn deref(&self)->&Self::Target;}" ++ callables;

/// Runs every row, and names each one that fails on a line of its own.
/// The number of a row is what rustc says. One with a first column is refused before flow, or as a gap.
pub fn sources(comptime execute: bool, cases: anytype) !void {
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const symbols = try a.create(@import("../mod.zig").names.Symbols);
    try symbols.init(a);
    const ts = try types(a);
    var failed: usize = 0;
    for (cases) |row| {
        const refused = @TypeOf(row[0]) != []const u8;
        const text, const expected = if (refused) .{ row[1], row[2] } else row;
        const wanted = if (execute) "value" else if (refused) "refused" else if (expected == 0) "accepted" else "fault";
        const got = outcome(execute, a, ts, symbols, text);
        const right = if (got) |x| switch (x) {
            .value => |n| execute and n == expected,
            .accepted => !execute and !refused and expected == 0,
            .fault => |code| !execute and (refused or code == expected),
        } else |_| refused;
        if (right) continue;
        failed += 1;
        debug.print("row failed: expected {s} {d}, got {any}: {s}\n", .{ wanted, expected, got, text });
    }
    if (failed != 0) return error.RowsFailed;
    var asked = try rustc.Rustc.open(a) orelse return;
    for (cases) |row| {
        const refused = @TypeOf(row[0]) != []const u8;
        const text, const expected = if (refused) .{ row[1], row[2] } else row;
        if (execute) try asked.value(text, expected) else try asked.check(try rustc.real(a, text), expected);
    }
    try asked.close();
}

const Outcome = union(enum) {
    accepted,
    fault: u16,
    value: @typeInfo(@typeInfo(@TypeOf(eval)).@"fn".return_type.?).error_union.payload,
};

fn outcome(comptime execute: bool, a: A, ts: ty.Types, symbols: anytype, text: []const u8) !Outcome {
    const r = try lowered(a, ts, symbols, if (execute) text else try mem.concat(a, u8, &.{ text, markers }));
    const out = try r.out;
    if (out == .fault) return .{ .fault = @backingInt(out.fault.code) };
    if (execute) return .{ .value = try eval(a, ts, &out.body, &.{}) };
    var made: usize = 0;
    // The machine of a coroutine is two bodies. An async closure has the one that makes its future too.
    for (r.checked.closures) |c| made += (if (c.coroutine == null) @as(usize, 1) else 2) + 2 * c.task.len;
    if (made != r.children.len) return error.MissingChild;
    if (r.children.len != 0 and (r.checked.closures[0].def != r.children[0].owner or r.children[0].phase != .lowered)) {
        return error.WrongChild;
    }
    return .accepted;
}

test "rust.flow generic variant loops check every iteration before expansion" {
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const symbols = try a.create(@import("../mod.zig").names.Symbols);
    try symbols.init(a);
    const ts = try types(a);
    const domains =
        \\ #[lang="blaze_enum"] trait Enum {}
        \\ #[lang="phantom_data"] struct Owns<T>;
        \\ #[lang="blaze_variants"] struct Variants<T> { t: Owns<T> }
        \\ struct Token(u8);
    ;
    const good = try outcome(false, a, ts, symbols,
        \\fn name<E: Enum>() -> &'static str {
        \\    inline for v in variants::<E>() { let i = v.index; return v.name; }
        \\    ""
        \\}
    ++ domains);
    try t.expect(good == .accepted);
    const active = try outcome(false, a, ts, symbols,
        \\fn encode<E: Enum>(v: &E, x: Token) {
        \\    inline for arm in v {
        \\        let moved = x;
        \\        let payload = arm.payload;
        \\        inline for field in payload { field.write(); }
        \\    }
        \\}
        \\trait Write { fn write(&self); }
        \\#[lang="blaze_fields"] struct Fields<T, P> { t: Owns<T>, p: Owns<P> }
    ++ domains);
    try t.expect(active == .accepted);
    const bad = try outcome(false, a, ts, symbols,
        \\fn twice<E: Enum>(x: Token) {
        \\    inline for _ in variants::<E>() { let moved = x; }
        \\}
    ++ domains);
    try t.expect(bad == .fault);
    try t.expectEqual(382, bad.fault);
}

test "rust.flow copy repeats keep the typed length without expanding operands" {
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const ts = try types(a);
    for ([_]usize{ 0, 1, 100000 }) |count| {
        const b = try fixture(a, ts, .repeated, count);
        const out = try flow.run(a, ts, &b.h, &b.types, .i32, true);
        try t.expect(out == .body);
        try t.expectEqual(0, out.body.operands.len);
        for (out.body.statements) |st| {
            if (st != .assign or st.assign.value != .repeat) continue;
            try t.expectEqual(count, ts.get(st.assign.value.repeat.len).ct_int.w0);
            break;
        } else return error.MissingRepeat;
    }
}

test "rust.flow failed if let drops the scrutinee before else starting in 2024" {
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const ts = try types(a);
    for ([_]bool{ false, true }) |early| {
        var input = try fixture(a, ts, .rescope, 0);
        input.h.edition = if (early) .rust2024 else .rust2021;
        var facts: @import("../flow/build/facts.zig").Facts = .{};
        try facts.behavior.put(a, input.types.local_ty[0], .drop);
        const b = try @import("../flow/build/mod.zig").withFacts(a, ts, &input.h, &input.types, .i32, true, facts);
        try flow.validate(&b);
        const branch = b.blocks[0].terminator.switch_int;
        const temp = branch.value.copy.local;
        var id: g.Block = branch.otherwise.?;
        var assigned = false;
        for (0..b.blocks.len) |_| {
            const block = b.blocks[@backingInt(id)];
            const range = block.statements;
            for (b.statements[range.start..][0..range.len]) |stmt| {
                if (stmt == .assign and stmt.assign.place.local == .ret) assigned = true;
            }
            switch (block.terminator) {
                .goto => |next| id = next,
                .drop => |drop| {
                    try t.expectEqual(temp, drop.place.local);
                    try t.expectEqual(!early, assigned);
                    break;
                },
                else => return error.MissingScrutineeDrop,
            }
        } else return error.MissingScrutineeDrop;
        const checked = try flow.lower(a, ts, &b);
        try t.expect(checked == .body);
    }
}

// The evaluator has no destructor or unwind operation. Keep the generated
// flag tests and successors, recording one digit per dropped marker.
fn traceDrops(a: A, ts: ty.Types, body: graph.Body) !graph.Body {
    const blocks = try a.dupe(g.BlockInfo, body.blocks);
    const locals = try a.alloc(g.LocalInfo, body.locals.len + 1);
    @memcpy(locals[0..body.locals.len], body.locals);
    locals[1].ty = .i32;
    locals[2].ty = .i32;
    locals[body.locals.len] = locals[0];
    const trace = g.Place.of(@fromBackingInt(@as(u32, @intCast(body.locals.len))));
    var stmts: ArrayList(g.Statement) = .empty;
    var targets: ArrayList(g.Target) = .empty;
    try targets.appendSlice(a, body.targets);
    var constants: [3]g.Operand = undefined;
    for (&constants, [_]u32{ 0, 10, 100 }) |*operand, n| {
        const term = try ts.make(.{ .ct_int = .{ .ty = .i32, .w0 = n, .w1 = 0, .w2 = 0, .w3 = 0 } });
        operand.* = .{ .constant = .{ .ty = .i32, .value = .{ .term = term } } };
    }
    for (blocks, 0..) |*block, i| {
        const start = stmts.items.len;
        if (i == 0) try stmts.append(a, .{ .assign = .{ .place = trace, .value = .{ .use = constants[0] } } });
        const r = block.statements;
        try stmts.appendSlice(a, body.statements[r.start..][0..r.len]);
        block.cleanup = false;
        switch (block.terminator) {
            .drop => |d| {
                try stmts.append(a, .{ .assign = .{
                    .place = trace,
                    .value = .{ .binary = .{ .op = .mul, .lhs = .{ .copy = trace }, .rhs = constants[1] } },
                } });
                try stmts.append(a, .{ .assign = .{
                    .place = trace,
                    .value = .{ .binary = .{ .op = .add, .lhs = .{ .copy = trace }, .rhs = .{ .copy = d.place } } },
                } });
                block.terminator = .{ .goto = d.target };
            },
            .assert => |op| {
                const at = targets.items.len;
                try targets.append(a, .{ .value = @intFromBool(op.expected), .block = op.target });
                block.terminator = .{ .switch_int = .{
                    .value = op.cond,
                    .ty = .bool,
                    .targets = .{ .start = @intCast(at), .len = 1 },
                    .otherwise = op.unwind.cleanup,
                } };
            },
            .return_ => {
                const ret = g.Place.of(.ret);
                try stmts.append(a, .{ .assign = .{
                    .place = ret,
                    .value = .{ .binary = .{ .op = .mul, .lhs = .{ .copy = ret }, .rhs = constants[2] } },
                } });
                try stmts.append(a, .{ .assign = .{
                    .place = ret,
                    .value = .{ .binary = .{ .op = .add, .lhs = .{ .copy = ret }, .rhs = .{ .copy = trace } } },
                } });
            },
            .unwind_resume => {
                try stmts.append(a, .{ .assign = .{ .place = .of(.ret), .value = .{ .use = .{ .copy = trace } } } });
                block.terminator = .return_;
            },
            .switch_int, .goto => {},
            else => return error.UnexpectedDropFixture,
        }
        block.statements = .{ .start = @intCast(start), .len = @intCast(stmts.items.len - start) };
    }
    var out = body;
    out.locals = locals;
    out.blocks = blocks;
    out.targets = targets.items;
    out.statements = stmts.items;
    out.statement_origins = try fill(a, hir.Origin, stmts.items.len, origin(0));
    try flow.validate(&out);
    return out;
}

test "rust.flow code must run once on both arms and before a loop or effect" {
    const Code = @import("../flow/fault.zig").Code;
    for ([_]struct { ?Code, []const u8 }{
        .{ null, "if yes { check() } else { !check() }" },
        .{ null, "let b = check(); while yes {} b" },
        .{ null, "if yes { return check(); } check()" },
        .{ .code_once, "if yes { check() } else { false }" },
        .{ .code_once, "check(); check()" },
        .{ .code_once, "let alias = check; alias()" },
        .{ .code_once, "let delayed = move || check(); delayed()" },
        .{ .code_once, "loop { if check() { break true; } }" },
        .{ .code_effect, "while yes {} check()" },
        .{ .code_effect, "side(); check()" },
        .{ .code_effect, "let check = || true; check()" },
    }) |case| {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const symbols = try a.create(@import("../mod.zig").names.Symbols);
        try symbols.init(a);
        const source = try mem.concat(a, u8, &.{
            "fn test(code check: fn()->bool, yes: bool)->bool { ", case[1],
            " } fn side() {} impl C for bool {} ",                 markers,
        });
        errdefer debug.print("source {s}\n", .{source});
        const r = try loweredIn(.blaze, .whole, a, try types(a), symbols, source);
        const result = try r.out;
        if (case[0]) |code| {
            try t.expect(result == .fault);
            try t.expectEqual(code, result.fault.code);
        } else try t.expect(result == .body);
    }
}
