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
const math = std.math;
const testing = std.testing;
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
    inline for (.{
        o.plus,                o.minus,               o.alternate,      o.zero,
        o.debug_hex == .lower, o.debug_hex == .upper, o.width != .none, o.precision != .none,
    }, 21..) |set, bit| {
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
        .literal => |value| try little(a, bytes, math.cast(u16, value) orelse return error.GapFormatCount),
        .arg => |index| try little(a, bytes, math.cast(u16, index) orelse return error.GapFormatCount),
    };
}

fn shared(ts: ty.Types, t: T) !T {
    return ts.make(.{ .ref = .{ .region = .re_erased, .mutability = .not, .ty = t } });
}

fn size(ts: ty.Types, n: usize) !T {
    return ts.make(.{ .ct_int = .{
        .ty = .usize,
        .w1 = 0,
        .w2 = 0,
        .w3 = 0,
        .w0 = math.cast(u32, n) orelse return error.GapFormatLength,
    } });
}

/// `derefs` references stand between the argument and what the function borrows.
const Call = struct { function: T, index: u32, derefs: u32 = 0 };
pub const Plan = struct {
    template: g.Operand,
    calls: []const Call,
    elem: T,
    array: T,
    finish: T,
};
pub const Plans = struct {
    entries: IdMap(usize, Plan) = .empty,
    constructors: IdMap(ids.Symbol, ids.Def) = .empty,
    finish: std.EnumMap(Finish, ids.Def) = .{},

    /// The library's functions that end a format. Only `from_str` can be called by a constant, and only a format
    /// that ends in one of the two `from_str` has an `Arguments::as_str`.
    const Finish = enum { new, from_str, from_str_nonconst };

    fn finishing(self: *Plans, q: anytype, owner: ids.Def, which: Finish) !ids.Def {
        if (self.finish.get(which)) |d| return d;
        const name = try q.symbol(@tagName(which));
        var found: ?ids.Def = null;
        for (q.inherentImpls(.{ .def = owner })) |parent| {
            for (q.children(parent)) |item| {
                if (q.kind(item) != .assoc_fn or q.name(item) != name) continue;
                if (found != null) return error.GapAmbiguousFormatBuilder;
                found = item;
            }
        }
        self.finish.put(which, found orelse return error.GapFormatBuilder);
        return found.?;
    }

    pub fn collect(self: *Plans, a: A, ts: ty.Types, q: anytype, t: *const typed.Typed, i: usize, f: *const F) !Plan {
        const owner = q.lang(.format_arguments) orelse return error.GapFormatArguments;
        const slot = q.lang(.format_argument) orelse return error.GapFormatArgument;
        if (f.args.len == 0) {
            if (f.pieces.len != 1) return error.GapFormatIndex;
            const finish = try self.finishing(q, owner, if (f.written) .from_str_nonconst else .from_str);
            const args = try ts.list(&.{.of(.region, .re_erased)});
            const data = try shared(ts, .prim(.str));
            try signature(ts, q, finish, args, &.{ data, t.expr_ty[i] });
            const plan: Plan = .{
                .template = .{ .constant = .{
                    .ty = data,
                    .value = .{ .bytes = .{ .text = f.pieces[0].text, .kind = .str } },
                } },
                .calls = &.{},
                .elem = .err,
                .array = .err,
                .finish = try ts.make(.{ .fn_def = .{ .def = finish, .args = args } }),
            };
            try self.entries.put(a, i, plan);
            return plan;
        }
        const finish = try self.finishing(q, owner, .new);
        const elem = try ts.make(.{ .adt = .{ .def = slot, .args = try ts.list(&.{.of(.region, .re_erased)}) } });
        // Keep all value slots first so implicit placeholder indices stay
        // consecutive even when several pieces share a dynamic count.
        var count_slots: std.AutoArrayHashMapUnmanaged(u32, u32) = .empty;
        var nvalues: u32 = 0;
        for (f.pieces) |piece| {
            if (piece == .arg) {
                nvalues = try math.add(u32, nvalues, 1);
            }
        }
        var bytes: Bytes = .empty;
        var calls: std.ArrayList(Call) = .empty;
        for (f.pieces) |piece| switch (piece) {
            .text => |sym| try literal(a, &bytes, q.text(sym)),
            .arg => |arg| {
                var options = arg.options;
                for ([_]*F.Amount{ &options.width, &options.precision }) |count| {
                    if (count.* != .arg) continue;
                    const index = count.arg;
                    if (index >= f.args.len) return error.GapFormatIndex;
                    _ = try derefs(ts, t.expr_ty[@backingInt(f.args[index])]);
                    const found = try count_slots.getOrPut(a, index);
                    if (!found.found_existing) found.value_ptr.* = try math.add(u32, nvalues, @intCast(found.index));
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
            },
        };
        if (count_slots.count() != 0) {
            const def = try body.formatConstructor(q, try q.symbol("from_usize"));
            const args = try ts.list(&.{.of(.region, .re_erased)});
            try signature(ts, q, def, args, &.{ try shared(ts, .usize), elem });
            const function = try ts.make(.{ .fn_def = .{ .def = def, .args = args } });
            for (count_slots.keys()) |index| {
                try calls.append(a, .{
                    .function = function,
                    .index = index,
                    .derefs = try derefs(ts, t.expr_ty[@backingInt(f.args[index])]),
                });
            }
        }
        try bytes.append(a, 0);
        const n = try size(ts, bytes.items.len);
        const m = try size(ts, calls.items.len);
        const data = try shared(ts, try ts.make(.{ .array = .{ .elem = .prim(.u8), .len = n } }));
        const array = try ts.make(.{ .array = .{ .elem = elem, .len = m } });
        const args = try ts.list(&.{ .of(.region, .re_erased), .of(.const_, n), .of(.const_, m) });
        try signature(ts, q, finish, args, &.{ data, try shared(ts, array), t.expr_ty[i] });
        const plan: Plan = .{
            .template = .{ .constant = .{
                .ty = data,
                .value = .{ .bytes = .{ .text = try q.symbol(bytes.items), .kind = .byte_str } },
            } },
            .calls = calls.items,
            .elem = elem,
            .array = array,
            .finish = try ts.make(.{ .fn_def = .{ .def = finish, .args = args } }),
        };
        try self.entries.put(a, i, plan);
        return plan;
    }
};

/// How many references lead from a count's argument to its `usize`.
fn derefs(ts: ty.Types, t: T) !u32 {
    var n: u32 = 0;
    var at = t;
    while (ts.get(at) == .ref) : (n += 1) at = ts.get(at).ref.ty;
    return if (at == T.usize) n else error.GapFormatCountType;
}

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
    const start = math.cast(u32, s.operands.items.len) orelse return error.TooManyOperands;
    const len: u32 = @intCast(args.len);
    _ = try math.add(u32, start, len);
    try s.operands.appendSlice(s.a, args);
    try s.invoke(.{ .constant = .{ .ty = function, .value = .zero_sized } }, .{ .start = start, .len = len }, d, o);
}

pub fn emit(s: anytype, i: usize, d: g.Place) anyerror!void {
    const f = s.h.exprs[i].format;
    const plan = s.facts.formats.entries.get(i) orelse return error.GapFormatFacts;
    const o = s.h.expr_origins[i];
    if (plan.calls.len == 0) return call(s, plan.finish, &.{plan.template}, d, o);
    const values = try s.a.alloc(g.Operand, f.args.len);
    for (values, f.args) |*value, e| {
        const p = try @import("adjust.zig").borrowed(s, e);
        value.* = try borrow(s, p, s.result(e), s.h.expr_origins[@backingInt(e)]);
    }
    const array: g.Place = if (s.arrays.get(@fromBackingInt(@as(u32, @intCast(i))))) |l|
        .of(l)
    else
        try s.temp(plan.array, o);
    const start = math.cast(u32, s.operands.items.len) orelse return error.TooManyOperands;
    const len: u32 = @intCast(plan.calls.len);
    _ = try math.add(u32, start, len);
    _ = try s.operands.addManyAsSlice(s.a, len);
    for (plan.calls, start..) |c, j| {
        const arg = try s.temp(plan.elem, o);
        var value = values[c.index];
        if (c.derefs != 0) {
            var p = value.copy;
            for (0..c.derefs + 1) |_| p = try s.project(p, .deref);
            value = try borrow(s, p, .usize, o);
        }
        try call(s, c.function, &.{value}, arg, o);
        const operand = try s.read(plan.elem, arg);
        s.operands.items[j] = operand;
    }
    try s.assign(
        array,
        .{ .aggregate = .{ .kind = .{ .array = plan.elem }, .fields = .{ .start = start, .len = len } } },
        o,
    );
    try call(s, plan.finish, &.{ plan.template, try borrow(s, array, plan.array, o) }, d, o);
}

test "rust.flow template byte counts, flags and implicit argument indexes" {
    const a = testing.allocator;
    var bytes: Bytes = .empty;
    defer bytes.deinit(a);
    try literal(a, &bytes, "hi");
    try placeholder(a, &bytes, .{});
    try placeholder(a, &bytes, .{ .width = .{ .literal = 256 } });
    try testing.expectEqualSlices(u8, &.{ 2, 'h', 'i', 0xc0, 0xc3, 32, 0, 0, 0x68, 0, 1 }, bytes.items);
    bytes.clearRetainingCapacity();
    try placeholder(a, &bytes, .{ .precision = .{ .arg = 2 } });
    try testing.expectEqualSlices(u8, &.{ 0xe5, 32, 0, 0, 0x70, 2, 0 }, bytes.items);
    bytes.clearRetainingCapacity();
    try literal(a, &bytes, &@as([128]u8, @splat(33)));
    try testing.expectEqualSlices(u8, &.{ 0x80, 128, 0 }, bytes.items[0..3]);
}
