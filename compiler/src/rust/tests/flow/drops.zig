const std = @import("std");
const g = @import("../../flow/graph.zig");
const ty = @import("../../types/ty.zig");
const A = std.mem.Allocator;

test "rust.flow consuming capture and partial struct move use field drop flags" {
    const rust = @import("../../mod.zig");
    const Input = struct {
        fn read(_: A, _: []const u8) anyerror![]const u8 {
            return
            \\fn f(x:Pair)->R {let take=move || x; let y=take(); y.0}
            \\fn invalid(x:Locked)->R {x.0}
            \\struct Locked(R);
            \\impl D for Locked {fn release(&mut self){}}
            \\#[lang="sized"] trait S {}
            \\#[lang="copy"] trait C {}
            \\#[lang="drop"] trait D {fn release(&mut self);}
            \\struct R(i32);
            \\struct Pair(R,R);
            \\impl D for R {fn release(&mut self){}}
            ;
        }
    };
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const symbols = try a.create(rust.names.Symbols);
    try symbols.init(a);
    const ts: ty.Types = .{ .global = try a.create(ty.Global), .local = try a.create(ty.Types.Local) };
    try ts.global.init(a);
    try ts.local.?.init(a);
    const names = try rust.names.build(a, .{ .symbols = symbols, .id = @fromBackingInt(0), .name = "sample", .file = "flow.rs", .read = Input.read, .edition = .rust2024 });
    var db = try rust.items.Database(rust.names.Crate).init(a, symbols, ts.global, &.{&names}, &.{names.rows.len}, 1, &rust.mono.above);
    var q = db.worker(a, 0);
    try q.buildIndex();
    const h = try rust.body.lower(a, &names, names.children(names.table.root)[0], symbols);
    const t = try rust.body.check(a, ts, &q, &h, .rust2024);
    var children: std.ArrayList(g.Body) = .empty;
    var cache: rust.flow.Cache = .{};
    const result = try rust.flow.family(a, ts, &q, &cache, &h, &t, t.expr_ty[@backingInt(h.value)], .rust2024, true, &children);
    try std.testing.expect(result == .body);
    try std.testing.expectEqual(1, children.items.len);
    for ([_]g.Body{ result.body, children.items[0] }) |body| {
        var calls: usize = 0;
        for (body.blocks) |bb| {
            try std.testing.expect(bb.terminator != .drop);
            if (bb.terminator == .call) calls += 1;
        }
        try std.testing.expect(calls >= 2);
    }
    const bad = try rust.body.lower(a, &names, names.children(names.table.root)[1], symbols);
    const typed = try rust.body.check(a, ts, &q, &bad, .rust2024);
    const rejected = try rust.flow.runWithItems(a, ts, &q, &cache, &bad, &typed, typed.expr_ty[@backingInt(bad.value)], .rust2024, true);
    try std.testing.expect(rejected == .fault);
    try std.testing.expectEqual(509, @backingInt(rejected.fault.code));
}

// Each number is the order of the drops as rustc runs them, one digit each.
test "rust.flow moves out of an enum payload drop the rest once" {
    const traits = "#[lang=\"copy\"] trait Copy {} #[lang=\"drop\"] trait Drop {fn drop(&mut self);} fn drop<T>(_:T){} struct D(*mut i32,i32); impl Drop for D{fn drop(&mut self){unsafe{*self.0=*self.0*10+self.1;}}} enum E{Two(D,D),One(D),No} enum W{In(E,D),Out} ";
    const run = " fn f()->i32{let mut n=0; go(&mut n,true); n}";
    const skip = " fn f()->i32{let mut n=0; go(&mut n,false); n}";
    inline for (.{
        .{ "fn go(l:*mut i32,c:bool){let o=E::Two(D(l,1),D(l,2)); if let E::Two(a,_)=o {if c {drop(a);} unsafe{*l=*l*10+5;}} unsafe{*l=*l*10+6;}}", 5162, 1562 },
        .{ "fn go(l:*mut i32,c:bool){let o=if c {E::Two(D(l,1),D(l,2))} else {E::One(D(l,3))}; match o {E::Two(_,b)=>drop(b), E::One(_)=>{}, E::No=>{}} unsafe{*l=*l*10+6;}}", 63, 261 },
        .{ "fn go(l:*mut i32,c:bool){let mut o=E::Two(D(l,1),D(l,2)); if c {if let E::Two(a,_)=o {drop(a);} o=E::One(D(l,3));} unsafe{*l=*l*10+6;} o=E::One(D(l,4)); unsafe{*l=*l*10+7;}}", 61274, 126374 },
        .{ "fn go(l:*mut i32,c:bool){let t=(D(l,4),W::In(E::Two(D(l,1),D(l,2)),D(l,3))); if c {if let W::In(E::Two(_,b),_)=t.1 {drop(b);}} unsafe{*l=*l*10+6;}}", 64123, 26413 },
        .{ "fn go(l:*mut i32,c:bool){let mut i=0; while i<2 {let o=E::Two(D(l,1),D(l,2)); if c==(i==0) {if let E::Two(_,b)=o {drop(b);}} i=i+1; unsafe{*l=*l*10+6;}}}", 612261, 261612 },
        .{ "union U{a:u32,b:u8} fn go(l:*mut i32,c:bool){let u=if c {U{b:3}} else {U{a:259}}; unsafe{*l=*l*10+u.b as i32;}}", 3, 3 },
    }) |row| {
        inline for (.{ skip, run }, .{ row[1], row[2] }) |end, expected| try @import("../programs.zig").expectSourceIn(.rust2024, traits ++ row[0] ++ end, expected);
    }
}

// The drops of rustc in the 2021 edition, then in the 2024 edition.
test "rust.flow temporaries of a block tail end where the edition says" {
    const traits = "#[lang=\"copy\"] trait Copy {} #[lang=\"drop\"] trait Drop {fn drop(&mut self);} fn drop<T>(_:T){} struct D(*mut i32,i32); impl Drop for D{fn drop(&mut self){unsafe{*self.0=*self.0*10+self.1;}}} enum E{Two(D,D),One(D),No} fn peek(_:&D)->i32{8} ";
    const skip = " fn f()->i32{let mut n=0; go(&mut n,false); n}";
    const run = " fn f()->i32{let mut n=0; go(&mut n,true); n}";
    inline for (.{
        .{ "fn go(l:*mut i32,_:bool){let x={let a=D(l,1); peek(&D(l,2))}; unsafe{*l=*l*10+x;}}", .{ 128, 128, 218, 218 } },
        .{ "fn go(l:*mut i32,_:bool){let x={let a=D(l,1); peek(&D(l,2))+{let b=D(l,3); peek(&D(l,4))}}; unsafe{*l=*l*10+x;}}", .{ 31436, 31436, 43226, 43226 } },
        .{ "fn go(l:*mut i32,c:bool){let _a=D(l,1); if c {let b=D(l,2); peek(&D(l,3)); peek(&D(l,4)); } else {let b=D(l,5); peek(&D(l,6));}}", .{ 651, 3421, 651, 3421 } },
        .{ "fn go(l:*mut i32,c:bool){let a=D(l,1); match if c {E::One(D(l,2))} else {E::No} {E::One(d)=>{peek(&D(l,3)); drop(d)}, E::Two(..)=>{}, E::No=>{}}}", .{ 1, 321, 1, 321 } },
        .{ "fn go(l:*mut i32,c:bool){inner(l,c); unsafe{*l=*l*10+7;}} fn inner(l:*mut i32,c:bool)->i32{let a=D(l,1); peek(&D(l,2))}", .{ 127, 127, 217, 217 } },
    }) |row| {
        inline for (.{ skip, run, skip, run }, [_]@import("../../ids.zig").Edition{ .rust2021, .rust2021, .rust2024, .rust2024 }, row[1]) |end, edition, expected| try @import("../programs.zig").expectSourceIn(edition, traits ++ row[0] ++ end, expected);
    }
}
