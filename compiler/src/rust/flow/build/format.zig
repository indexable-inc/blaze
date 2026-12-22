//! The template indexes constructor results, not source expressions. Repeated
//! placeholders can require different constructors for one shared argument.
const std = @import("std");
const IdMap = @import("../../map.zig").Map;
const body = @import("../../body/mod.zig");
const hir = @import("../../body/hir.zig");
const typed = @import("../../body/typed.zig");
const ids = @import("../../ids.zig");
const ty = @import("../../types/ty.zig");
const fold = @import("../../types/fold.zig");
const g = @import("../graph.zig");
const A = std.mem.Allocator;
const T = ty.Ty;
const F = hir.Format;
const Bytes = std.ArrayList(u8);

fn little(a: A, bytes: *Bytes, value: anytype) !void {
    const dst = try bytes.addManyAsSlice(a, @sizeOf(@TypeOf(value)));
    std.mem.writeInt(@TypeOf(value), dst[0..@sizeOf(@TypeOf(value))], value, .little);
}

fn literal(a: A, bytes: *Bytes, text: []const u8) !void {
    var rest = text;
    while (rest.len != 0) {
        var n = @min(rest.len, 65535);
        while (n < rest.len and rest[n] & 0xc0 == 0x80) n -= 1;
        if (n == 0) return error.GapFormatEncoding;
        if (n < 128) {
            try bytes.append(a, @intCast(n));
        } else {
            try bytes.append(a, 0x80);
            try little(a, bytes, @as(u16, @intCast(n)));
        }
        try bytes.appendSlice(a, rest[0..n]);
        rest = rest[n..];
    }
}

fn placeholder(a: A, bytes: *Bytes, o: F.Options) !void {
    var flags: u32 = o.fill;
    flags |= @as(u32, switch (o.alignment) {
        .left => 0,
        .right => 1,
        .center => 2,
        .none => 3,
    }) << 29;
    inline for (.{ o.plus, o.minus, o.alternate, o.zero, o.debug_hex == .lower, o.debug_hex == .upper, o.width != .none, o.precision != .none }, 21..) |set, bit| {
        if (set) flags |= 1 << bit;
    }
    const custom = flags != (' ' | (3 << 29));
    var tag: u8 = if (custom) 0xc1 else 0xc0;
    if (o.width != .none) tag |= 2;
    if (o.precision != .none) tag |= 4;
    if (o.width == .arg) tag |= 16;
    if (o.precision == .arg) tag |= 32;
    try bytes.append(a, tag);
    if (custom) try little(a, bytes, flags);
    for ([_]F.Amount{ o.width, o.precision }) |count| switch (count) {
        .none => {},
        .literal => |value| try little(a, bytes, std.math.cast(u16, value) orelse return error.GapFormatCount),
        .arg => |index| try little(a, bytes, std.math.cast(u16, index) orelse return error.GapFormatCount),
    };
}

fn shared(ts: ty.Types, t: T) !T {
    return ts.make(.{ .ref = .{ .region = .re_erased, .mutability = .not, .ty = t } });
}

fn size(ts: ty.Types, n: usize) !T {
    return ts.make(.{ .ct_int = .{ .ty = .usize, .w1 = 0, .w2 = 0, .w3 = 0, .w0 = std.math.cast(u32, n) orelse return error.GapFormatLength } });
}

const Call = struct { function: T, index: u32 };
pub const Plan = struct {
    template: g.Operand,
    calls: []const Call,
    elem: T,
    array: T,
    finish: T,
};
pub const Plans = struct {
    entries: IdMap(usize, Plan) = .empty,
    sources: IdMap(ids.Def, u32) = .empty,
    constructors: IdMap(ids.Symbol, ids.Def) = .empty,
    elem: ?T = null,
    finish: ?ids.Def = null,

    pub fn collect(self: *Plans, a: A, ts: ty.Types, q: anytype, t: *const typed.Typed, i: usize, f: *const F) !Plan {
        const owner = q.lang(.format_arguments) orelse return error.GapFormatArguments;
        const slot = q.lang(.format_argument) orelse return error.GapFormatArgument;
        if (self.finish == null) {
            const name = try q.symbol("new");
            for (q.inherentImpls(.{ .def = owner })) |parent| for (q.children(parent)) |item| {
                if (q.kind(item) != .assoc_fn or q.name(item) != name) continue;
                if (self.finish != null) return error.GapAmbiguousFormatBuilder;
                self.finish = item;
            };
        }
        const finish = self.finish orelse return error.GapFormatBuilder;
        const elem = try ts.make(.{ .adt = .{ .def = slot, .args = try ts.list(&.{.of(.region, .re_erased)}) } });
        self.elem = elem;
        // Keep all value slots first so implicit placeholder indices stay
        // consecutive even when several pieces share a dynamic count.
        var count_slots: std.AutoArrayHashMapUnmanaged(u32, u32) = .empty;
        var nvalues: u32 = 0;
        for (f.pieces) |piece| if (piece == .arg) {
            nvalues = try std.math.add(u32, nvalues, 1);
        };
        var bytes: Bytes = .empty;
        var calls: std.ArrayList(Call) = .empty;
        for (f.pieces) |piece| switch (piece) {
            .text => |sym| try literal(a, &bytes, q.text(sym)),
            .arg => |arg| {
                var options = arg.options;
                for ([_]*F.Amount{ &options.width, &options.precision }) |count| {
                    if (count.* != .arg) continue;
                    const index = count.arg;
                    if (index >= f.args.len or t.expr_ty[@backingInt(f.args[index])] != T.usize) return error.GapFormatCountType;
                    const found = try count_slots.getOrPut(a, index);
                    if (!found.found_existing) found.value_ptr.* = try std.math.add(u32, nvalues, @intCast(found.index));
                    count.arg = found.value_ptr.*;
                }
                try placeholder(a, &bytes, options);
                if (arg.index >= f.args.len) return error.GapFormatIndex;
                const entry = try self.constructors.getOrPut(a, arg.constructor);
                if (!entry.found_existing) entry.value_ptr.* = try body.formatConstructor(q, arg.constructor);
                const def = entry.value_ptr.*;
                const value = t.expr_ty[@backingInt(f.args[arg.index])];
                const args = try ts.list(&.{ .of(.region, .re_erased), .of(.ty, value) });
                try signature(ts, q, def, args, &.{ try shared(ts, value), elem });
                const function = try ts.make(.{ .fn_def = .{ .def = def, .args = args } });
                try calls.append(a, .{ .function = function, .index = arg.index });
                try self.sources.put(a, def, 0);
            },
        };
        if (count_slots.count() != 0) {
            const def = try body.formatConstructor(q, try q.symbol("from_usize"));
            const args = try ts.list(&.{.of(.region, .re_erased)});
            try signature(ts, q, def, args, &.{ try shared(ts, .usize), elem });
            const function = try ts.make(.{ .fn_def = .{ .def = def, .args = args } });
            for (count_slots.keys()) |index| try calls.append(a, .{ .function = function, .index = index });
            try self.sources.put(a, def, 0);
        }
        try bytes.append(a, 0);
        const n = try size(ts, bytes.items.len);
        const m = try size(ts, calls.items.len);
        const data = try shared(ts, try ts.make(.{ .array = .{ .elem = .prim(.u8), .len = n } }));
        const array = try ts.make(.{ .array = .{ .elem = elem, .len = m } });
        const args = try ts.list(&.{ .of(.region, .re_erased), .of(.const_, n), .of(.const_, m) });
        try signature(ts, q, finish, args, &.{ data, try shared(ts, array), t.expr_ty[i] });
        try self.sources.put(a, finish, 1);
        const plan: Plan = .{
            .template = .{ .constant = .{ .ty = data, .value = .{ .bytes = .{ .text = try q.symbol(bytes.items), .kind = .byte_str } } } },
            .calls = calls.items,
            .elem = elem,
            .array = array,
            .finish = try ts.make(.{ .fn_def = .{ .def = finish, .args = args } }),
        };
        try self.entries.put(a, i, plan);
        return plan;
    }
};

fn signature(ts: ty.Types, q: anytype, def: ids.Def, args: T, expected: []const T) !void {
    const gen = try q.generics(def);
    if (gen.count() != ts.items(args).len) return error.GapFormatGenerics;
    for (ts.items(args), 0..) |arg, i| if (arg.sort != gen.at(@intCast(i)).sort) return error.GapFormatGenerics;
    const sig = try q.signature(def);
    const terms = ts.items(ts.get(sig.sig).sig.tys);
    if (terms.len != expected.len) return error.GapFormatSignature;
    for (terms, expected) |actual, want| {
        if (try fold.erase(ts, try fold.subst(ts, actual.term(), args)) != want) return error.GapFormatSignature;
    }
}

fn borrow(s: anytype, p: g.Place, t: T, o: hir.Origin) anyerror!g.Operand {
    const dest = try s.temp(try shared(s.ts, t), o);
    s.region += 1;
    try s.assign(dest, .{ .ref = .{ .kind = .shared, .region = @fromBackingInt(s.region), .place = p } }, o);
    return .{ .copy = dest };
}

fn call(s: anytype, function: T, args: []const g.Operand, d: g.Place, o: hir.Origin) anyerror!void {
    const start = std.math.cast(u32, s.operands.items.len) orelse return error.TooManyOperands;
    const len: u32 = @intCast(args.len);
    _ = try std.math.add(u32, start, len);
    try s.operands.appendSlice(s.a, args);
    const next = try s.block();
    s.finish(.{ .call = .{ .callee = .{ .constant = .{ .ty = function, .value = .zero_sized } }, .args = .{ .start = start, .len = len }, .dest = d, .target = next, .unwind = s.unwind(s.active.items.len) } }, o);
    s.start(next);
}

pub fn emit(s: anytype, i: usize, d: g.Place) anyerror!void {
    const f = s.h.exprs[i].format;
    const plan = s.facts.formats.entries.get(i) orelse return error.GapFormatFacts;
    const o = s.h.expr_origins[i];
    const values = try s.a.alloc(g.Operand, f.args.len);
    for (values, f.args) |*value, e| {
        const p = try @import("adjust.zig").borrowed(s, e);
        value.* = try borrow(s, p, s.result(e), s.h.expr_origins[@backingInt(e)]);
    }
    const array = try s.temp(plan.array, o);
    const start = std.math.cast(u32, s.operands.items.len) orelse return error.TooManyOperands;
    const len: u32 = @intCast(plan.calls.len);
    _ = try std.math.add(u32, start, len);
    _ = try s.operands.addManyAsSlice(s.a, len);
    for (plan.calls, start..) |c, j| {
        const arg = try s.temp(plan.elem, o);
        try call(s, c.function, &.{values[c.index]}, arg, o);
        s.operands.items[j] = try s.read(plan.elem, arg);
    }
    try s.assign(array, .{ .aggregate = .{ .kind = .{ .array = plan.elem }, .fields = .{ .start = start, .len = len } } }, o);
    try call(s, plan.finish, &.{ plan.template, try borrow(s, array, plan.array, o) }, d, o);
}

test "rust.flow template byte counts, flags and implicit argument indexes" {
    const a = std.testing.allocator;
    var bytes: Bytes = .empty;
    defer bytes.deinit(a);
    try literal(a, &bytes, "hi");
    try placeholder(a, &bytes, .{});
    try placeholder(a, &bytes, .{ .width = .{ .literal = 256 } });
    try std.testing.expectEqualSlices(u8, &.{ 2, 'h', 'i', 0xc0, 0xc3, 32, 0, 0, 0x68, 0, 1 }, bytes.items);
    bytes.clearRetainingCapacity();
    try placeholder(a, &bytes, .{ .precision = .{ .arg = 2 } });
    try std.testing.expectEqualSlices(u8, &.{ 0xe5, 32, 0, 0, 0x70, 2, 0 }, bytes.items);
    bytes.clearRetainingCapacity();
    try literal(a, &bytes, &@as([128]u8, @splat(33)));
    try std.testing.expectEqualSlices(u8, &.{ 0x80, 128, 0 }, bytes.items[0..3]);
}

test "rust.flow format uses the resolved constructor per piece and borrows its input once" {
    const rust = @import("../../mod.zig");
    const Fixture = struct {
        fn read(_: A, _: []const u8) anyerror![]const u8 {
            return
            \\fn f(x:i32,n:usize){x+n;}
            \\#[lang="sized"] trait S {}
            \\#[lang="copy"] trait C {}
            \\#[lang="drop"] trait D {}
            \\#[lang="format_argument"] struct Slot<'a>(&'a u8);
            \\#[lang="format_arguments"] struct Packet<'a>(&'a u8);
            \\impl<'a> Slot<'a> {
            \\    fn from_usize(x:&usize)->Slot<'_> {loop{}}
            \\    fn first<T>(x:&T)->Slot<'_> {loop{}}
            \\    fn second<T>(x:&T)->Slot<'_> {loop{}}
            \\}
            \\impl<'a> Packet<'a> {
            \\    unsafe fn new<const N:usize,const M:usize>(x:&'a [u8;N],y:&'a [Slot<'a>;M])->Packet<'a> {loop{}}
            \\}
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
    const names = try rust.names.build(a, .{ .symbols = symbols, .id = @fromBackingInt(0), .name = "sample", .file = "flow.rs", .read = Fixture.read, .edition = .rust2024 });
    var db = try rust.items.Database(rust.names.Crate).init(a, symbols, ts.global, &.{&names}, &.{names.rows.len}, 1, &rust.mono.above);
    var q = db.worker(a, 0);
    try q.buildIndex();
    var h = try rust.body.lower(a, &names, names.children(names.table.root)[0], symbols);
    const exprs = try a.dupe(hir.Node, h.exprs);
    h.exprs = exprs;
    const binary = for (exprs) |*n| {
        if (n.* == .binary) break n;
    } else return error.MissingInput;
    const f: F = .{ .args = &.{ binary.binary.lhs, binary.binary.rhs }, .pieces = &.{
        .{ .arg = .{ .index = 0, .constructor = try q.symbol("first"), .options = .{ .width = .{ .arg = 1 } } } },
        .{ .text = try q.symbol(" ") },
        .{ .arg = .{ .index = 0, .constructor = try q.symbol("second"), .options = .{ .precision = .{ .arg = 1 } } } },
    } };
    binary.* = .{ .format = &f };
    const checked = try rust.body.check(a, ts, &q, &h, .rust2024);
    var cache: @import("../mod.zig").Cache = .{};
    const out = try @import("../mod.zig").runWithItems(a, ts, &q, &cache, &h, &checked, .unit, .rust2024, true);
    try std.testing.expect(out == .body);
    var calls: usize = 0;
    for (out.body.blocks) |block| {
        if (block.terminator != .call) continue;
        const callee = block.terminator.call.callee.constant;
        const def = ts.get(callee.ty).fn_def.def;
        const expected = [_][]const u8{ "first", "second", "from_usize", "new" };
        try std.testing.expect(calls < expected.len);
        try std.testing.expectEqualStrings(expected[calls], q.text(q.name(def)));
        calls += 1;
    }
    try std.testing.expectEqual(4, calls);
}
