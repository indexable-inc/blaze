const std = @import("std");
const ids = @import("../../ids.zig");
const format = @import("../../names/format.zig");
const assembly = @import("../../names/builtin/asm.zig");
const t = @import("../../syntax/tree.zig");
const h = @import("../hir.zig");
const mod = @import("mod.zig");
const Error = mod.Error;
const I = t.Index;
const A = std.mem.Allocator;

pub const State = struct {
    assemblies: []h.Asm = &.{},
    formats: []h.Format = &.{},
};

fn alloc(comptime T: type, a: A, pool: *[]T, data: T) Error!*const T {
    if (pool.len == 0) pool.* = try a.alloc(T, 4);
    const value = &pool.*[0];
    pool.* = pool.*[1..];
    value.* = data;
    return value;
}

pub fn lower(b: anytype, i: I, x: @FieldType(t.Node, "expr_builtin")) Error!h.Node {
    if (comptime !@hasField(@TypeOf(b.names.*), "builtins")) return error.BuiltinExpression;
    const place = b.placeOf(i);
    const state = &b.names.builtins;
    const saved = b.buffer;
    defer b.buffer = saved;
    if (state.offsets.get(place)) |offset| {
        b.buffer = offset.ty.buffer;
        const count = std.math.cast(u32, offset.fields.len) orelse return error.BodyTooLarge;
        const start = try mod.reserve(u32, b.a, &b.words, count);
        for (offset.fields, start..) |name, j| b.words.items[j] = @backingInt(name);
        return .{ .offset_of = .{ .ty = try b.tyNode(offset.ty.node), .fields = .{ .start = start, .len = count } } };
    }
    const input = state.inputs.get(.{ .buffer = b.buffer, .token = @backingInt(x.name) }) orelse return error.BuiltinExpression;
    const out = b.names.output(place) orelse return error.BuiltinOperands;
    b.buffer = out.buffer;
    const tree = b.tree();
    if (tree.tag(out.node) != .expr_tuple) return error.BuiltinOperands;
    const nodes = tree.list(tree.as(.expr_tuple, out.node).elems);
    var args = Operands(@TypeOf(b)){ .b = b, .nodes = nodes };
    switch (input) {
        .assembly => |s| {
            if (s.kind != .inline_) return error.StaticAssembly;
            if (s.ranges.len != nodes.len) return error.BuiltinOperands;
            args.ranges = s.ranges;
            const value = try s.lower(h.Path, b.a, &args);
            if (args.index != nodes.len) return error.BuiltinOperands;
            return .{ .asm_ = try alloc(h.Asm, b.a, &b.builtins.assemblies, value) };
        },
        .format => |f| {
            if (f.args.len != nodes.len) return error.BuiltinOperands;
            const value = f.lower(b.a, &args) catch |err| switch (err) {
                error.Overflow => return error.BodyTooLarge,
                else => |e| return e,
            };
            return .{ .format = try alloc(h.Format, b.a, &b.builtins.formats, value) };
        },
    }
}

fn Operands(comptime B: type) type {
    return struct {
        const Self = @This();
        b: B,
        nodes: []const I,
        ranges: []const assembly.Range = &.{},
        index: usize = 0,

        // Ranges point into the original tokens. Names resolved a second buffer
        // with exactly one tuple element per range, preserving hygiene.
        fn next(self: *Self, range: assembly.Range) Error!I {
            if (self.index >= self.ranges.len) return error.BuiltinOperands;
            const actual = self.ranges[self.index];
            if (range.start != actual.start or range.end != actual.end) return error.BuiltinOperands;
            defer self.index += 1;
            return self.nodes[self.index];
        }
        pub fn expr(self: *Self, range: assembly.Range) Error!h.Expr {
            return self.b.expr(try self.next(range));
        }
        pub fn constant(self: *Self, range: assembly.Range) Error!ids.Def {
            const b = self.b;
            const node = try self.next(range);
            if (b.tree().tag(node) == .expr_path) {
                const tree = b.tree();
                const i = tree.as(.expr_path, node).path;
                const path = tree.as(.path, i);
                if (path.qself != .none) return error.AssemblyConstant;
                for (tree.list(path.segments)) |seg| {
                    if (tree.as(.segment, seg).args != .none) return error.AssemblyConstant;
                }
                const p = try b.lookup(i);
                if (p.res == .def and p.unresolved == 0) {
                    const kind = b.names.row(p.res.def).kind;
                    if (kind == .const_ or kind == .param_const) return p.res.def;
                }
            }
            const d = b.child(node) catch |err| switch (err) {
                error.MissingDefinition => return error.AssemblyConstant,
                else => return err,
            };
            if (b.names.row(d).kind != .anon_const) return error.AssemblyConstant;
            return d;
        }
        pub fn symbol(self: *Self, range: assembly.Range) Error!*const h.Path {
            const b = self.b;
            const node = try self.next(range);
            if (b.tree().tag(node) != .expr_path) return error.AssemblySymbol;
            const path = b.tree().as(.expr_path, node).path;
            return b.path(path, try b.lookup(path));
        }
        pub fn expression(self: *Self, index: u32, _: format.Arg) Error!h.Expr {
            if (index >= self.nodes.len) return error.BuiltinOperands;
            return self.b.expr(self.nodes[index]);
        }
        pub fn formatConstructor(self: *Self, style: format.Style) Error!ids.Symbol {
            return switch (style) {
                inline else => |v| self.b.symbols.intern("new_" ++ @tagName(v)),
            };
        }
    };
}
